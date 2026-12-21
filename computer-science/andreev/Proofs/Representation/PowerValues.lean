import SolveTime
import CoefficientBits
import Mathlib.Data.Matrix.Basic

open Andreev.Projection Matrix
open scoped BigOperators

namespace Andreev.Bit

/-- Multiplication by the matrix of powers evaluates the coefficient vector. -/
theorem powerValues_mul {K R : Type} [Field K] [Fintype R] {k : ℕ}
    (u : R → K) (P : BoundedPolynomial K k) :
    (fun r (j : Fin (k + 1)) => u r ^ j.val : Matrix R (Fin (k + 1)) K) *ᵥ
      (fun j => P.val.coeff j.val) = (fun r => P.val.eval (u r)) := by
  funext r
  change (∑ j : Fin (k + 1), u r ^ j.val * P.val.coeff j.val) = P.val.eval (u r)
  rw [Fin.sum_univ_eq_sum_range (fun j => u r ^ j * P.val.coeff j),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le P.property)]
  simp only [mul_comm]

/-- More distinct evaluation rows than the degree cap determine the coefficients. -/
theorem powerValues_unique {K R : Type} [Field K] [Fintype R] {k : ℕ}
    (u : R → K) (hinj : Function.Injective u)
    (h : k < Fintype.card R) (P : BoundedPolynomial K k) (v : Fin (k + 1) → K) :
    (fun r (j : Fin (k + 1)) => u r ^ j.val : Matrix R (Fin (k + 1)) K) *ᵥ
      v = (fun r => P.val.eval (u r)) ↔ v = (fun j => P.val.coeff j.val) := by
  let e := boundedPolynomialEquiv (E := K) k
  let Q := e.symm v
  have hv : (fun j : Fin (k + 1) => Q.val.coeff j.val) = v := e.apply_symm_apply v
  constructor
  · intro hm
    have he : (fun r => Q.val.eval (u r)) = (fun r => P.val.eval (u r)) := by
      rw [← powerValues_mul u Q, hv]
      exact hm
    have hPQ : Q = P := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
      · intro r
        rw [Polynomial.eval_sub, sub_eq_zero]
        exact congrFun he r
      · have hdeg : (Q.val - P.val).natDegree ≤ k := by
          simpa only [max_self] using Polynomial.natDegree_sub_le_of_le Q.property P.property
        exact hdeg.trans_lt h
    simpa only [hPQ] using hv.symm
  · rintro rfl
    exact powerValues_mul u P

#print axioms powerValues_mul
#print axioms powerValues_unique

end Andreev.Bit
