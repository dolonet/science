import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Two

open Finset Polynomial
open scoped BigOperators

variable {K : Type} [Field K] [DecidableEq K]

/-- The nodal polynomial evaluated at a field element. -/
def nodalValue (S : Finset K) (t : K) : K :=
  ∏ z ∈ S, (t - z)

/-- The product with the possible factor at the evaluation point removed. -/
def nodalSlope (S : Finset K) (t : K) : K :=
  nodalValue (S.erase t) t

theorem nodalValue_ne_zero {S : Finset K} {t : K} (ht : t ∉ S) :
    nodalValue S t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hz => sub_ne_zero.mpr (fun h => ht (h.symm ▸ hz))

theorem nodalSlope_ne_zero (S : Finset K) (t : K) : nodalSlope S t ≠ 0 :=
  nodalValue_ne_zero (Finset.not_mem_erase t S)

theorem interpolate_unique (S : Finset K) (a : K → K) :
    ∃! p : Polynomial K, p ∈ Polynomial.degreeLT K S.card ∧
      ∀ t ∈ S, Polynomial.eval t p = a t := by
  have hid : Set.InjOn (id : K → K) S := fun _ _ _ _ h => h
  refine ⟨Lagrange.interpolate S id a, ⟨mem_degreeLT.mpr ?_, ?_⟩, ?_⟩
  · exact Lagrange.degree_interpolate_lt a hid
  · exact fun _ ht => Lagrange.eval_interpolate_at_node a hid ht
  · intro p hp
    exact Lagrange.eq_interpolate_of_eval_eq a hid (mem_degreeLT.mp hp.1) hp.2

theorem off_nodes (S : Finset K) {p : Polynomial K}
    (hp : p ∈ Polynomial.degreeLT K S.card) {t : K} (ht : t ∉ S) :
    Polynomial.eval t p = nodalValue S t *
      ∑ z ∈ S, Polynomial.eval z p / ((t - z) * nodalSlope S z) := by
  have hid : Set.InjOn (id : K → K) S := fun _ _ _ _ h => h
  have hdiff : ∀ z ∈ S, t ≠ id z := fun z hz h => ht (h.symm ▸ hz)
  calc
    p.eval t = (Lagrange.interpolate S id (fun z => p.eval z)).eval t :=
      congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hid (mem_degreeLT.mp hp))
    _ = _ := by
      rw [Lagrange.eval_interpolate_not_at_node _ hdiff]
      simp only [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal,
        id_eq, nodalSlope, nodalValue, div_eq_mul_inv, mul_inv_rev, mul_assoc]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ac_rfl

#print axioms nodalValue_ne_zero
#print axioms nodalSlope_ne_zero
#print axioms interpolate_unique
#print axioms off_nodes

end Andreev.Two
