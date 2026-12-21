import PowerTest

open Finset
open scoped BigOperators

namespace Andreev.Signs

theorem sign_sum {K : Type} [Fintype K] (H : K → ℝ) (P Z : Finset K)
    (hp : ∀ x, H x ≤ 1) (hz : ∀ x ∈ Z, H x = 0)
    (hn : ∀ x, x ∉ P → x ∉ Z → H x = -1) :
    (∑ x : K, H x) ≤ 2 * (P.card : ℝ) + Z.card - Fintype.card K := by
  classical
  calc
    (∑ x : K, H x) ≤
        ∑ x : K, (2 * (if x ∈ P then 1 else 0) + (if x ∈ Z then 1 else 0) - 1 : ℝ) := by
      apply sum_le_sum
      intro x _
      by_cases hxP : x ∈ P
      · by_cases hxZ : x ∈ Z <;> norm_num [hxP, hxZ] <;> linarith [hp x]
      · by_cases hxZ : x ∈ Z
        · norm_num [hxP, hxZ, hz x hxZ]
        · norm_num [hxP, hxZ, hn x hxP hxZ]
    _ = _ := by
      simp [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, mul_comm]

end Andreev.Signs

#print axioms Andreev.Signs.sign_sum
