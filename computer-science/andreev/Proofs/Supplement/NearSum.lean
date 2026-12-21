import Andreev.Projection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.NearTable

open Polynomial Andreev.Projection
open scoped BigOperators

/-- A full table has a unique polynomial of degree at most `q - 2` exactly when its sum is zero. -/
theorem sum_rule {K : Type} [Field K] [Fintype K] (y : K → K) :
    (∑ x, y x) = 0 ↔
      ∃! f : BoundedPolynomial K (Fintype.card K - 2), ∀ x, f.val.eval x = y x := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have pred_lt : q - 1 < q := by omega
  let weight (x : K) : Polynomial K := (X - C x) ^ (q - 1)
  have weight_degree (x : K) : (weight x).natDegree = q - 1 := by
    simp [weight, (monic_X_sub_C x).natDegree_pow]
  have weight_coeff (x : K) : (weight x).coeff (q - 1) = 1 := by
    rw [← weight_degree x]
    exact ((monic_X_sub_C x).pow (q - 1)).coeff_natDegree
  let P : Polynomial K := ∑ x, C (y x) * (1 - weight x)
  have eval_P (z : K) : P.eval z = y z := by
    dsimp only [P]
    rw [eval_finset_sum, Finset.sum_eq_single z]
    · simp [weight, show q - 1 ≠ 0 by omega]
    · intro x _ hx
      simp [weight, FiniteField.pow_card_sub_one_eq_one (z - x) (sub_ne_zero.mpr hx.symm), q]
    · simp
  have P_degree : P.natDegree ≤ q - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro x _
    exact (natDegree_C_mul_le _ _).trans (by
      simpa only [natDegree_one, weight_degree, Nat.zero_le, max_eq_right] using natDegree_sub_le 1 (weight x))
  have P_coeff : P.coeff (q - 1) = -(∑ x, y x) := by
    change (∑ x, C (y x) * (1 - weight x)).coeff (q - 1) = _
    simp [finset_sum_coeff, coeff_C_mul, coeff_sub, coeff_one, weight_coeff,
      show q - 1 ≠ 0 by omega, Finset.sum_neg_distrib]
  have bounded_degree (f : BoundedPolynomial K (q - 2)) : f.val.natDegree < q - 1 :=
    f.property.trans_lt (by omega)
  constructor
  · intro hy
    have cap : P.natDegree ≤ q - 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_cases h : n = q - 1
      · simp [h, P_coeff, hy]
      · exact coeff_eq_zero_of_natDegree_lt (P_degree.trans_lt (by omega))
    refine ⟨⟨P, cap⟩, eval_P, ?_⟩
    intro f hf
    apply boundedPolynomial_eval_injective (q - 2) (by omega)
    exact funext fun x => (hf x).trans (eval_P x).symm
  · rintro ⟨f, hf, _⟩
    have hP : P = f.val := by
      apply eq_of_degrees_lt_of_eval_finset_eq Finset.univ
      · rw [Finset.card_univ]
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (P_degree.trans_lt pred_lt))
      · rw [Finset.card_univ]
        exact degree_le_natDegree.trans_lt
          (WithBot.coe_lt_coe.mpr ((bounded_degree f).trans pred_lt))
      · intro x _
        exact (eval_P x).trans (hf x).symm
    rw [← neg_eq_zero, ← P_coeff, hP]
    exact coeff_eq_zero_of_natDegree_lt (bounded_degree f)

end Andreev.NearTable

#print axioms Andreev.NearTable.sum_rule
