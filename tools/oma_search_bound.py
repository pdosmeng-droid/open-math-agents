#!/usr/bin/env python3
"""Find Mathlib / formal-conjectures theorems relevant to a counting target
(e.g. g(n) = number of groups of order n, Erdos1160), without paying the
~15-minute `import Mathlib` compile for every guess.

Strategy (cheap -> expensive):
  1. GREP  - scan theorem/lemma/def declarations in the source trees for
             keyword combinations (group enumeration, isomorphism classes,
             finite group count, p-group bounds). No Lean involved.
  2. PROBE - emit ONE Lean file with `#check @name` + `#print axioms name`
             for the shortlisted candidates, so a single compile validates
             that they exist and are axiom-clean. The caller runs lean once.

This is a search aid, not a prover: a theorem appearing here is a CANDIDATE.
Only an `example` that compiles with `#print axioms` in the whitelist counts
as directly usable (as GPT's round-4 acceptance criteria states).

Usage:
  python3 tools/oma_search_bound.py --grep --keywords group,isomorphism,card
  python3 tools/oma_search_bound.py --grep --target g --json out.json
  python3 tools/oma_search_bound.py --probe names.txt --out Probe.lean
  python3 tools/oma_search_bound.py --root /path/to/formal-conjectures --grep

Read-only on the repos; writes only the --out / --json files you name.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

DEFAULT_FC = Path(__file__).resolve().parent.parent / ".oma" / "formal-conjectures"

# Declaration start: theorem / lemma / def / abbrev / structure / instance,
# possibly with `private`, `@[attrs]`, `noncomputable`, `protected` prefixes.
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|axiom)\s+([A-Za-z_][\w'.]*)",
    re.M,
)

# Keyword groups: a declaration is a candidate if its source line or the
# few lines after the declaration contain enough of these.
DEFAULT_KEYWORDS = [
    "group", "isomorphism", "isomorphic", "finite", "card", "order",
    "ncard", "quotient", "p-group", "pgroup", "sylow", "enumeration",
]


def source_files(root: Path) -> list[Path]:
    """Lean sources in a Mathlib-ish tree, skipping build artifacts."""
    out: list[Path] = []
    for base in [root / "Mathlib", root / "FormalConjectures", root]:
        if base.is_dir():
            for p in base.rglob("*.lean"):
                s = p.as_posix()
                if "/.lake/" in s or "/build/" in s:
                    continue
                out.append(p)
    # de-dup by path, keep stable order
    seen: set[str] = set()
    uniq = []
    for p in out:
        if p.as_posix() not in seen:
            seen.add(p.as_posix())
            uniq.append(p)
    return uniq


def grep_candidates(roots: list[Path], keywords: list[str],
                    target: str, max_per_file: int, min_hits: int = 2,
                    focus: str = "") -> list[dict]:
    kw = [k.lower() for k in keywords]
    pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(?:theorem|lemma|def|abbrev|structure|instance|axiom)\s+"
                     r"([A-Za-z_][\w'.]*)", re.M)
    focus_low = focus.lower()
    results: list[dict] = []
    for root in roots:
        for path in source_files(root):
            # --focus restricts to a single module/file path fragment.
            if focus_low and focus_low not in path.as_posix().lower():
                continue
            try:
                text = path.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            for m in pat.finditer(text):
                name = m.group(1)
                # Look at the declaration line + following 240 chars for keywords.
                snippet = text[m.start():m.start() + 240]
                s_low = snippet.lower()
                hits = [k for k in kw if k in s_low]
                target_hit = bool(target and target.lower() in s_low)
                if target_hit:
                    hits.insert(0, f"target:{target}")
                # Require either the target token or at least min_hits keywords,
                # so a lone "card" in a cardinality-space file doesn't flood.
                if not target_hit and len(hits) < min_hits:
                    continue
                line = text.count("\n", 0, m.start()) + 1
                results.append({
                    "name": name,
                    "kind": m.group(0).strip().split()[0],
                    "file": str(path),
                    "line": line,
                    "keywords": hits[:8],
                    "snippet": re.sub(r"\s+", " ", snippet)[:200],
                })
                if len([r for r in results if r["file"] == str(path)]) >= max_per_file:
                    break
    # de-dup by (name, file)
    seen = set()
    uniq = []
    for r in results:
        key = (r["name"], r["file"])
        if key not in seen:
            seen.add(key)
            uniq.append(r)
    return uniq


def emit_probe(names: list[str], out: Path) -> None:
    lines = [
        "-- Auto-generated by oma_search_bound.py --probe",
        "-- Compile once; #check prints the type, #print axioms audits it.",
        "import Mathlib",
        "",
    ]
    for n in names:
        lines += [f"#check @{n}", f"#print axioms {n}", ""]
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"wrote {out} ({len(names)} candidates)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=DEFAULT_FC,
                    help="formal-conjectures / Mathlib root (default: .oma/formal-conjectures)")
    ap.add_argument("--mathlib", type=Path, default=None,
                    help="additional Mathlib source root to scan")
    ap.add_argument("--grep", action="store_true", help="scan declarations for keywords")
    ap.add_argument("--keywords", default=",".join(DEFAULT_KEYWORDS),
                    help="comma-separated keywords")
    ap.add_argument("--target", default="", help="extra target token, e.g. g or 1160")
    ap.add_argument("--max-per-file", type=int, default=25)
    ap.add_argument("--min-hits", type=int, default=2,
                    help="min keyword hits for a non-target declaration (default 2)")
    ap.add_argument("--focus", default="",
                    help="restrict scan to files whose path contains this fragment")
    ap.add_argument("--json", default=None, help="write grep results as JSON")
    ap.add_argument("--probe", default=None,
                    help="file containing one fully-qualified declaration name per line")
    ap.add_argument("--out", default=None, help="output Lean probe file for --probe")
    args = ap.parse_args()

    if args.probe:
        names = [ln.strip() for ln in Path(args.probe).read_text().splitlines()
                 if ln.strip() and not ln.startswith("#")]
        out = Path(args.out or "SearchProbe.lean")
        emit_probe(names, out)
        return

    roots = [args.root]
    if args.mathlib:
        roots.append(args.mathlib)
    else:
        ml = args.root / ".lake" / "packages" / "mathlib"
        if ml.is_dir():
            roots.append(ml)

    kws = [k.strip() for k in args.keywords.split(",") if k.strip()]
    results = grep_candidates(roots, kws, args.target, args.max_per_file,
                              min_hits=args.min_hits, focus=args.focus)
    print(f"# candidates={len(results)} roots={[str(r) for r in roots]}")
    for r in results[:80]:
        print(f"{r['name']}\t{r['kind']}\t{r['file']}:{r['line']}\t[{','.join(r['keywords'][:4])}]")
    if args.json:
        Path(args.json).write_text(json.dumps(results, indent=2, ensure_ascii=False),
                                   encoding="utf-8")
        print(f"# wrote {args.json}")


if __name__ == "__main__":
    main()
