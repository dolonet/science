import CityWords

namespace Andreev.Direct

theorem target_sum {d M : ℕ} (size : M ≤ 2^d) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (2^d), f (cityTarget d M i)) =
      (2^d-M)*f 0 + ∑ j : Fin M, f (j.val+1) := by
  have split : 2^d - M + M = 2^d := Nat.sub_add_cancel size
  conv_lhs =>
    rw [← split, Finset.sum_range_add]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1))]
  congr 1
  · calc
      _ = ∑ _ ∈ Finset.range (2^d-M), f 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have bound := Finset.mem_range.mp hi
        congr 1
        unfold cityTarget
        omega
      _ = _ := by simp
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    unfold cityTarget
    omega

#print axioms Andreev.Direct.target_sum

end Andreev.Direct
