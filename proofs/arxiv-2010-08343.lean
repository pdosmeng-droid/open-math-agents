import OMAStatements.S_arxiv_2010_08343

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  let G := fromCols (1 : Matrix (Fin k) (Fin k) F) A
  let H := fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)
  change Function.Surjective H.mulVec ∧
    ∀ c : Fin k ⊕ Fin r → F, H *ᵥ c = 0 ↔ ∃ x : Fin k → F, x ᵥ* G = c
  have hH (c : Fin k ⊕ Fin r → F) (j : Fin r) :
      (H *ᵥ c) j = c (Sum.inr j) - ∑ i : Fin k, c (Sum.inl i) * A i j := by
    change (∑ t : Fin k ⊕ Fin r, H j t * c t) = _
    rw [Fintype.sum_sum_type]
    change (∑ i : Fin k, -(A i j) * c (Sum.inl i)) +
      (∑ l : Fin r, (1 : Matrix (Fin r) (Fin r) F) j l * c (Sum.inr l)) = _
    simp [Matrix.one_apply, ite_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] <;>
      simp [mul_comm, add_comm]
  have hLeft (x : Fin k → F) (i : Fin k) :
      (x ᵥ* G) (Sum.inl i) = x i := by
    change (∑ l : Fin k, x l * (1 : Matrix (Fin k) (Fin k) F) l i) = x i
    simp [Matrix.one_apply, mul_ite]
  have hRight (x : Fin k → F) (j : Fin r) :
      (x ᵥ* G) (Sum.inr j) = ∑ i : Fin k, x i * A i j := by
    rfl
  constructor
  · intro y
    refine ⟨Sum.elim (fun _ : Fin k => (0 : F)) y, ?_⟩
    funext j
    rw [hH]
    simp
  · intro c
    constructor
    · intro hc
      refine ⟨fun i => c (Sum.inl i), ?_⟩
      funext t
      cases t with
      | inl i => exact hLeft _ i
      | inr j =>
        rw [hRight]
        have hj := congrFun hc j
        rw [hH] at hj
        exact (sub_eq_zero.mp hj).symm
    · rintro ⟨x, rfl⟩
      funext j
      simp only [hH, hLeft, hRight, sub_self, Pi.zero_apply]
