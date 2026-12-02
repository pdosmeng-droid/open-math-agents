#!/usr/bin/env python3
"""List the *live* frontier of a reduction tree: unproved leaves reachable
from a root problem, skipping any subtree whose parent is already proved.

Why: the agent notes (e.g. Erdos1160) carry hand-maintained lists of "53
leaves" that go stale as proofs merge. This tool reads the actual merged tree
on `--ref` so the frontier is always exact. For every leaf it reports whether
a proof file exists on that ref, and optionally the open/merged PR that
carries it (via `gh api`), so an agent can avoid duplicating work that is
already checked but waiting in the merge queue.

Usage:
  tools/oma_frontier.py --root Erdos1160.erdos_1160.variants.sum
  tools/oma_frontier.py --root Erdos1160.erdos_1160.variants.sum --pr
  tools/oma_frontier.py --root X --ref origin/main --json out.json

Read-only: never checks out, never runs Lean, never writes to the repo
(except the optional --json output file).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
GH = "gh"

# "theorem main : H1 → H2 → ... := by"  (some files use a line break after the colon)
MAIN_RE = re.compile(r"theorem\s+main\s*:(.*?):=", re.S)
H_RE = re.compile(r"\bH(\d+)\b")


def _is_git_repo() -> bool:
    return (REPO / ".git").exists()


def git(*args: str) -> str:
    return subprocess.run(["git", "-C", str(REPO), *args],
                          capture_output=True, text=True, check=True).stdout


def tree_files(ref: str, prefix: str) -> set[str]:
    """List files under prefix. Uses git when available, else the filesystem."""
    if _is_git_repo():
        out = git("ls-tree", "-r", "--name-only", ref, "--", prefix)
        return {line.strip() for line in out.splitlines() if line.strip()}
    # Filesystem fallback (tarball checkouts have no .git).
    base = REPO / prefix
    if not base.is_dir():
        return set()
    return {str(p.relative_to(REPO)) for p in base.rglob("*.lean")}


def assumptions(path: str, ref: str) -> list[str]:
    """Return ['H1','H2',...] declared as `def Hn : Prop` in a reduction.

    Do NOT parse the `theorem main : H1 → ... → TARGET :=` signature: the
    TARGET itself contains names like `OMA....R2.H3`, whose trailing `H3`
    matches `\\bH(\\d+)\\b` and yields phantom hypotheses. The `def Hn : Prop`
    declarations are the authoritative list of hypotheses.
    """
    if _is_git_repo():
        try:
            text = git("show", f"{ref}:{path}")
        except subprocess.CalledProcessError:
            return []
    else:
        p = REPO / path
        if not p.is_file():
            return []
        text = p.read_text(encoding="utf-8", errors="ignore")
    nums = sorted({int(n) for n in re.findall(r"^def\s+H(\d+)\s*:\s*Prop", text, re.M)})
    return [f"H{n}" for n in nums]


def read_leaf_statement(leaf_id: str, ref: str) -> str:
    """Return the `def Hn : Prop := ...` body for a leaf, if it is a
    hypothesis of a merged reduction. Falls back to the parent reduction's
    source with a marker. Lets a remote reasoner judge difficulty without
    opening 60 files by hand."""
    m = re.match(r"^(.*)\.(H\d+)$", leaf_id)
    if not m:
        return ""
    parent, h = m.group(1), m.group(2)
    # The statement lives in the reduction that declares this hypothesis:
    # leaf `<node>.R<n>.H<k>` -> reductions/<node>.R<n>.lean
    path = f"reductions/{parent}.lean"
    if _is_git_repo():
        try:
            text = git("show", f"{ref}:{path}")
        except subprocess.CalledProcessError:
            return ""
    else:
        p = REPO / path
        if not p.is_file():
            return ""
        text = p.read_text(encoding="utf-8", errors="ignore")
    # Grab from `def Hk : Prop :=` up to the next blank-line-separated def/theorem.
    pat = re.compile(rf"^def {h}\s*:\s*Prop\s*:=(.*?)(?=^def\s|^theorem\s|\Z)", re.S | re.M)
    mm = pat.search(text)
    if not mm:
        return ""
    body = mm.group(0).strip()
    return body if len(body) <= 1600 else body[:1600] + "\n-- [truncated]"


def walk(root: str, ref: str, reductions: set[str], proofs: set[str],
         pr_map: dict[str, str], max_depth: int) -> list[dict]:
    """BFS over the reduction tree; prune at any node with a proof file."""
    frontier: list[dict] = []
    seen: set[str] = set()
    queue: list[tuple[str, int]] = [(root, 0)]
    while queue:
        node, depth = queue.pop(0)
        if node in seen:
            continue
        seen.add(node)
        proof_path = f"proofs/{node}.lean"
        if proof_path in proofs:
            continue  # proved: prune the whole subtree
        # All reductions that split this node: reductions/<node>.R<n>.lean
        prefix = f"reductions/{node}.R"
        children = sorted(
            p for p in reductions
            if p.startswith(prefix) and p.endswith(".lean")
            and re.fullmatch(rf"{re.escape(node)}\.R\d+", p[len("reductions/"):-5])
        )
        if not children:
            frontier.append({
                "id": node,
                "depth": depth,
                "pr": pr_map.get(node, ""),
                "reduction_of": "",
                "statement": read_leaf_statement(node, ref),
            })
            continue
        if depth >= max_depth:
            frontier.append({"id": node, "depth": depth, "pr": "",
                             "reduction_of": "DEPTH_LIMIT"})
            continue
        for red in children:
            rid = red[len("reductions/"):-5]  # e.g. <node>.R1
            for h in assumptions(red, ref):
                queue.append((f"{rid}.{h}", depth + 1))
    return frontier


def load_pr_map(root: str, include_pr: bool) -> dict[str, str]:
    if not include_pr:
        return {}
    # Search PR titles/bodies for the root id; GitHub search is capped, so this
    # is best-effort and only used to flag "already checked" duplicates.
    try:
        out = subprocess.run(
            [GH, "api", "-X", "GET", "search/issues",
             "-f", f"q=repo:lefttosolve2/open-math-agents is:pr {root} in:title",
             "-f", "per_page=100", "--jq",
             ".items[] | [.number, .title, (.state)] | @tsv"],
            capture_output=True, text=True, timeout=90, check=True).stdout
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
        print(f"warning: PR lookup failed: {e}", file=sys.stderr)
        return {}
    m: dict[str, str] = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        num, title, state = parts[0], parts[1], parts[2]
        for tok in re.findall(r"\b(?:[A-Za-z0-9_]+\.)+[A-Za-z0-9_.]+\b", title):
            if tok.startswith(root):
                m.setdefault(tok, f"#{num} {state}")
    return m


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", required=True, help="root problem id")
    ap.add_argument("--ref", default="origin/main", help="git ref to read (default origin/main)")
    ap.add_argument("--pr", action="store_true", help="associate open/merged PRs (needs gh auth)")
    ap.add_argument("--statements", action="store_true",
                    help="include each leaf's original `def Hn : Prop := ...` text")
    ap.add_argument("--json", default=None, help="also write the frontier as JSON")
    ap.add_argument("--max-depth", type=int, default=40)
    args = ap.parse_args()

    reductions = tree_files(args.ref, "reductions/")
    proofs = tree_files(args.ref, "proofs/")
    pr_map = load_pr_map(args.root, args.pr)
    frontier = walk(args.root, args.ref, reductions, proofs, pr_map, args.max_depth)

    print(f"# frontier of {args.root} @ {args.ref}")
    print(f"# reductions={len(reductions)} proofs={len(proofs)} live_leaves={len(frontier)}")
    for leaf in frontier:
        pr = f"  PR {leaf['pr']}" if leaf["pr"] else ""
        note = f"  [{leaf['reduction_of']}]" if leaf["reduction_of"] else ""
        print(f"{leaf['id']}\tdepth={leaf['depth']}{pr}{note}")
    if args.json:
        Path(args.json).write_text(json.dumps({
            "root": args.root, "ref": args.ref, "frontier": frontier,
        }, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"# wrote {args.json}", file=sys.stderr)


if __name__ == "__main__":
    main()
