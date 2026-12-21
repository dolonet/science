import TourReadLength
import CostJohnson
import SmallOrders

namespace Andreev.Direct

open DG285.Plane Andreev.Cost Andreev.Network

theorem tour_cap {m l : ℕ} (hm : 1 ≤ m) (room : 8*m*l^2 < 4^m) :
    l ≤ johnson (4^m) ∧ johnson (4^m)+l+1 ≤ 4^m := by
  have hfour : 4 ≤ (4 : ℕ)^m := by
    conv_lhs => rw [← pow_one 4]
    exact Nat.pow_le_pow_right (by decide) hm
  have hq : 2 ≤ (4 : ℕ)^m := by omega
  have hlog : Real.logb 2 ((4 : ℝ)^m) = 2 * (m : ℝ) := by
    rw [Real.logb_pow (by norm_num : (0 : ℝ) < 4)]
    have hbase : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num,
        Real.logb_pow (by norm_num : (0 : ℝ) < 2),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [hbase, mul_comm]
  have hcap : l ≤ johnson (4^m) := by
    apply (johnson_test hq).2
    push_cast
    rw [hlog]
    calc
      4 * (l : ℝ)^2 * (2 * (m : ℝ)) = 8 * (m : ℝ) * (l : ℝ)^2 := by ring
      _ < (4 : ℝ)^m := by exact_mod_cast room
  have hup := (johnson_range (4^m) hq).2
  exact ⟨hcap, by omega⟩

#print axioms Andreev.Direct.tour_cap

end Andreev.Direct
