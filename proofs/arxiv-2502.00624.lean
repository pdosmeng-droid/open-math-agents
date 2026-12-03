import OMAStatements.S_arxiv_2502_00624

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  classical
  intro K instK m L d hL hd
  have leftInv {A B : Matrix (Fin m) (Fin m) K} (h : B * A = 1) : A⁻¹ = B := by
    first
    | apply Matrix.inv_eq_left_inv <;> assumption
    | apply Matrix.inv_eq_right_inv <;> assumption
    | exact?
  have geom (A : Matrix (Fin m) (Fin m) K)
      (hA : ∀ i j : Fin m, i ≤ j → A i j = 0) :
      (∑ k ∈ Finset.range m, (-A) ^ k) * (1 + A) = 1 := by
    -- A nonzero entry of the r-th power must lie at least r rows below its column.
    have hp (r : ℕ) : ∀ i j : Fin m,
        i.val < j.val + r → ((-A) ^ r) i j = 0 := by
      induction r with
      | zero =>
        intro i j hij
        have hne : i ≠ j := by rintro rfl; omega
        simp [Matrix.one_apply, hne]
      | succ r ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro t ht
        by_cases h : t.val ≤ j.val
        · change ((-A) ^ r) i t * (-(A t j)) = 0
          rw [hA t j h, neg_zero, mul_zero]
        · rw [ih i t (by omega), zero_mul]
    have hz : (-A) ^ m = 0 := by
      ext i j
      apply hp m i j
      have hi := i.isLt
      omega
    have hs (r : ℕ) :
        (∑ k ∈ Finset.range r, (-A) ^ k) * (1 + A) = 1 - (-A) ^ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ, mul_neg]
        abel
    simpa only [hz, sub_zero] using hs m
  refine ⟨leftInv (geom L hL), ?_⟩
  let D := Matrix.diagonal d
  let E := Matrix.diagonal fun i => (d i)⁻¹
  have row (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
      (E * M) i j = (d i)⁻¹ * M i j := by
    first
    | apply Matrix.diagonal_mul
    | simp [E, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul]
  have hED : E * D = 1 := by
    ext i j
    rw [row]
    by_cases h : i = j
    · subst j
      simp [D, hd]
    · simp [D, Matrix.diagonal_apply, Matrix.one_apply, h]
  change (D + L)⁻¹ = (∑ k ∈ Finset.range m, (-(D⁻¹ * L)) ^ k) * D⁻¹
  rw [leftInv hED]
  apply leftInv
  rw [mul_assoc, mul_add, hED]
  apply geom (E * L)
  intro i j hij
  rw [row, hL i j hij, mul_zero]
