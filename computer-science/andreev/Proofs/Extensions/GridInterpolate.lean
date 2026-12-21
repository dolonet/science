import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Lines

open Polynomial Finset
open scoped BigOperators

noncomputable def gridWeight {K T : Type} [Field K] [Fintype T] [DecidableEq T]
    (a : T → K) (x : K) (i : T) : K :=
  ∏ j : T, if i = j then 1 else (x - a j) / (a i - a j)

private theorem eval_grid_basis {K T : Type} [Field K] [Fintype T] [DecidableEq T]
    (a : T → K) (x : K) (i : T) :
    (Lagrange.basis univ a i).eval x = gridWeight a x i := by
  rw [Lagrange.basis, eval_prod, gridWeight, ← prod_erase univ (by rw [if_pos rfl])]
  refine prod_congr rfl fun j hj => ?_
  have hji := ne_of_mem_erase hj
  simp [Lagrange.basisDivisor, hji.symm, div_eq_mul_inv, mul_comm]

theorem grid_eval {K T : Type} [Field K] [Fintype T] [DecidableEq T]
    (a : T → K) (inj : Function.Injective a) (p : K[X]) (deg : p.natDegree < Fintype.card T)
    (x : K) : p.eval x = ∑ i : T, gridWeight a x i * p.eval (a i) := by
  have bound : p.degree < ↑(univ : Finset T).card := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast deg)
  calc
    p.eval x = (Lagrange.interpolate univ a (fun i => p.eval (a i))).eval x :=
      congrArg (eval x) (Lagrange.eq_interpolate (inj.injOn _) bound)
    _ = _ := by
      simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, eval_grid_basis,
        mul_comm]

end Andreev.Lines

#print axioms Andreev.Lines.grid_eval
