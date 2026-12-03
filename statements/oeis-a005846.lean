import Mathlib

/-!
# A005846: Primes of the form k^2 + k + 41.

Source: https://oeis.org/A005846
Credit: @pdosmeng-droid

The OEIS entry carries the comment of T. D. Noe (31 Aug 2009):

> Contrary to the last comment, Mollin's Theorem 2.1 shows that any A is possible
> if the Prime k-tuples Conjecture is assumed.

It answers an earlier comment of Luis Rodriguez, who observed that for `B = 41` the
polynomial `n^2 + n + B` is prime only for `n = 0, ..., 39`.

"Mollin's Theorem 2.1" is R. A. Mollin, *Prime-Producing Quadratics*, Amer. Math.
Monthly 104 (1997), 529--544: assuming the Prime k-tuples Conjecture, for every `A`
there is `B` such that `n^2 + n + B` is prime for all `n = 0, 1, ..., A`.

We state that conditional result, with the Prime k-tuples Conjecture as an explicit
hypothesis.  The conjecture is not in Mathlib, so it is spelled out below in its
standard form: every admissible tuple of linear forms takes prime values infinitely
often.
-/

open scoped BigOperators

namespace OMA.S_oeis_a005846

/-- The Prime k-tuples Conjecture: for every `k ≥ 2` and every tuple of linear forms
`a i * n + b i` with positive leading coefficients that is admissible (no prime
divides every value of the product), there are infinitely many `n` at which all the
forms are prime. -/
def PrimeTuplesConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (a : Fin k → ℕ) (b : Fin k → ℕ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, Nat.Prime (a i * n + b i)}

/-- Mollin's Theorem 2.1, as quoted in OEIS A005846: assuming the Prime k-tuples
Conjecture, every `A` is possible, i.e. there is `B` such that `n ^ 2 + n + B` is
prime for `n = 0, 1, ..., A`. -/
theorem main : PrimeTuplesConjecture →
    ∀ A : ℕ, ∃ B : ℕ, ∀ n : ℕ, n ≤ A → Nat.Prime (n ^ 2 + n + B) := by
  sorry

end OMA.S_oeis_a005846
