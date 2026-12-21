import OrbitSpan
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots

namespace Andreev.Subfield

open Polynomial

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J] {d : ℕ}

theorem det_degree (M : Matrix J J K[X]) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ d * Fintype.card J := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have productDegree : (∏ i : J, M (σ i) i).natDegree ≤ d * Fintype.card J := by
    calc
      _ ≤ ∑ i : J, (M (σ i) i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ : J, d := Finset.sum_le_sum fun i _ => h (σ i) i
      _ = _ := by simp [Nat.mul_comm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign
  · simpa only [sign, one_smul] using productDegree
  · simpa only [sign, Units.neg_smul, one_smul, natDegree_neg] using productDegree

theorem det_avoid [Fintype K] (M : Matrix J J K[X]) (h : ∀ i j, (M i j).natDegree ≤ d)
    (room : d * Fintype.card J < Fintype.card K - 1)
    (start : (M.map (Polynomial.eval 0)).det ≠ 0) :
    ∃ v : K, v ≠ 0 ∧ (M.map (Polynomial.eval v)).det ≠ 0 := by
  have evalDet (v : K) : M.det.eval v = (M.map (Polynomial.eval v)).det :=
    (evalRingHom v).map_det M
  have detNonzero : M.det ≠ 0 := by
    intro hz
    exact start (by rw [← evalDet, hz, eval_zero])
  have degreeBound : (X * M.det).natDegree < Fintype.card K := by
    calc
      _ ≤ X.natDegree + M.det.natDegree := natDegree_mul_le
      _ ≤ 1 + d * Fintype.card J := by
        rw [natDegree_X]
        exact Nat.add_le_add_left (det_degree M h) 1
      _ < _ := Nat.lt_sub_iff_add_lt'.mp room
  obtain ⟨v, hv⟩ := (X * M.det).exists_eval_ne_zero_of_natDegree_lt_card
    (mul_ne_zero X_ne_zero detNonzero)
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using degreeBound)
  rw [eval_mul, eval_X, evalDet] at hv
  exact ⟨v, (mul_ne_zero_iff.mp hv).1, (mul_ne_zero_iff.mp hv).2⟩

#print axioms Andreev.Subfield.det_degree
#print axioms Andreev.Subfield.det_avoid

end Andreev.Subfield
