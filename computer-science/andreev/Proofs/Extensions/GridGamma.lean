import FieldTower

namespace Andreev.Lines

open Polynomial

/-- The roots of `X^(P²) - X` cannot exhaust the larger field. -/
theorem grid_gamma {K : Type} [Field K] [Fintype K] (P r : ℕ) (hp : 1 < P) (hr : 2 ≤ r)
    (card : Fintype.card K = P ^ (2 * r)) : ∃ g : K, (g ^ P) ^ P ≠ g := by
  classical
  by_contra! h
  have hp2 : 1 < P ^ 2 := Nat.one_lt_pow (by decide) hp
  let f : K[X] := X ^ (P ^ 2) - X
  have hdeg : f.natDegree = P ^ 2 := by
    have hlt : (X : K[X]).natDegree < (X ^ (P ^ 2) : K[X]).natDegree := by
      simpa only [natDegree_X, natDegree_X_pow] using hp2
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _)
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (hdeg.symm ▸ hp2)
  have hcard : (Finset.univ : Finset K).card ≤ f.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x _
    apply (mem_roots hf).2
    have hx := h x
    rw [← pow_mul, ← pow_two] at hx
    simp [f, hx]
  rw [Finset.card_univ, card, hdeg] at hcard
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp (by omega : 2 < 2 * r))) hcard

#print axioms Andreev.Lines.grid_gamma

end Andreev.Lines
