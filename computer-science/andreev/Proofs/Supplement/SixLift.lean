import SixValue
import Mathlib.Algebra.Polynomial.BigOperators

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem six_lift (a b : K) (card : Fintype.card K = 2^20) (Z : K[X])
    (hZ : Z.degree < 30) :
    ∃ U : K[X], U.degree < 90 ∧
      (∀ t ∈ sixT, rootAt U (kval a b t) = Z.eval (kval a b t)) ∧
      ∀ v : K, externalCheck a b U v = 0 := by
  let P := (sixT.map (fun t => X + C (kval a b t))).prod
  have evalP (v : K) : P.eval v = siteProduct a b v sixT := by
    simp [P, siteProduct, eval_list_prod, List.map_map, Function.comp_def]
  refine ⟨Z^2 + P * Z, ?_, ?_, ?_⟩
  · have hZ' : Z.natDegree ≤ 29 :=
      natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ hZ)
    have hP : P.natDegree ≤ 60 := by
      calc
        P.natDegree ≤ ((sixT.map (fun t => X + C (kval a b t))).map natDegree).sum :=
          natDegree_list_prod_le _
        _ = 60 := by
          simp only [List.map_map, Function.comp_def, natDegree_X_add_C, List.map_const',
            sixT_length, List.sum_const_nat, Nat.one_mul, Nat.mul_one]
    have hsq : (Z^2).natDegree ≤ 89 := (natDegree_pow_le_of_le 2 hZ').trans (by decide)
    have hmul : (P * Z).natDegree ≤ 89 := natDegree_mul_le_of_le hP hZ'
    exact lt_of_le_of_lt (degree_le_of_natDegree_le (natDegree_add_le_of_degree_le hsq hmul))
      (by decide)
  · intro t ht
    have hz : P.eval (kval a b t) = 0 := by
      rw [evalP, siteProduct]
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨t, ht, CharTwo.add_self_eq_zero _⟩
    apply frobenius_inj K 2
    change rootAt (Z^2 + P * Z) (kval a b t)^2 = Z.eval (kval a b t)^2
    simp [rootAt_sq card, hz]
  · intro v
    rw [externalCheck, ← evalP, eval_add, eval_pow, eval_mul]
    by_cases hz : P.eval v = 0
    · simp [hz, absTr_zero]
    · have hquot :
          (Z.eval v ^ 2 + P.eval v * Z.eval v) / P.eval v ^ 2 =
            (Z.eval v / P.eval v) ^ 2 + Z.eval v / P.eval v := by
        field_simp [hz]
        ring
      rw [hquot, absTr_add, absTr_sq card, CharTwo.add_self_eq_zero]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.six_lift
