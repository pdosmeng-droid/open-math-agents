import Mathlib

open Filter
open scoped BigOperators

namespace Round3

variable (g : ℕ → ℕ)

theorem window3 (d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Finset.Ico (d*4+1) (d*8)).filter (fun n => d ∣ n), g n)
      = g (d*5) + g (d*6) + g (d*7) := by
  have hs : (Finset.Ico (d*4+1) (d*8)).filter (fun n => d ∣ n)
      = {d*5, d*6, d*7} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hl, hu⟩, j, rfl⟩
      have lo : 5 ≤ j := by
        by_contra! h
        have := Nat.mul_le_mul_left d (show j ≤ 4 by omega)
        omega
      have hi : j ≤ 7 := by
        by_contra! h
        have := Nat.mul_le_mul_left d (show 8 ≤ j by omega)
        omega
      interval_cases j <;> simp
    · rintro (rfl | rfl | rfl) <;>
        exact ⟨⟨by omega, by omega⟩, by simp⟩
  have h56 : d*5 ≠ d*6 := by omega
  have h57 : d*5 ≠ d*7 := by omega
  have h67 : d*6 ≠ d*7 := by omega
  simp [hs, h56, h57, h67, add_assoc]

#print axioms Round3.window3
end Round3
