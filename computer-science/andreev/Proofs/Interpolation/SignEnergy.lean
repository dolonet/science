import PowerTest

open Finset
open scoped BigOperators

namespace Andreev.Signs

/-- The squared sum of translates equals the sum of their correlations. -/
theorem sign_energy {K : Type} [Field K] [Fintype K] (H : K → ℝ) (S : Finset K) :
    (∑ x : K, (∑ y ∈ S, H (x - y)) ^ 2) =
      ∑ y ∈ S, ∑ z ∈ S, ∑ x : K, H x * H (x + (y - z)) := by
  calc
    _ = ∑ x : K, ∑ y ∈ S, ∑ z ∈ S, H (x - y) * H (x - z) := by
      simp only [pow_two, sum_mul]
      simp only [mul_sum]
    _ = ∑ y ∈ S, ∑ z ∈ S, ∑ x : K, H (x - y) * H (x - z) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro y _
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_sub_cancel]

end Andreev.Signs

#print axioms Andreev.Signs.sign_energy
