import SiteFactors

namespace Andreev.Subfield

open Finset Polynomial
open scoped BigOperators

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]
variable {x : V → K} {d : V × V → K}

theorem piece_nonzero (hx : Function.Injective x) (i : V) :
    (piece x i).eval (x i) ≠ 0 := by
  rw [piece, eval_prod, prod_ne_zero_iff]
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx h).symm)

theorem piece_zero (x : V → K) {i j : V} (ne : i ≠ j) :
    (piece x i).eval (x j) = 0 := by
  rw [piece, eval_prod]
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨ne.symm, mem_univ j⟩) (by simp)

theorem slice_detect (hx : Function.Injective x) {j : V} (eq : slice x d j = 0) :
    ∀ i, d (i, j) = 0 := by
  intro i
  have evaluated := congrArg (eval (x i)) eq
  rw [slice, eval_zero, eval_finset_sum, sum_eq_single_of_mem i (mem_univ i)] at evaluated
  · rw [eval_mul, eval_C] at evaluated
    exact (mul_eq_zero.mp evaluated).resolve_right (piece_nonzero hx i)
  · intro k _ hki
    rw [eval_mul, piece_zero x hki, mul_zero]

#print axioms Andreev.Subfield.piece_nonzero
#print axioms Andreev.Subfield.piece_zero
#print axioms Andreev.Subfield.slice_detect

end Andreev.Subfield
