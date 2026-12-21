import TourCard
import CostJohnson

namespace Andreev.Direct

theorem factorial_tail (m t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) :
    t ^ (m - t) ≤ (m - 1).factorial := by
  induction m, hm using Nat.le_induction with
  | base => simpa using Nat.factorial_pos (t - 1)
  | succ m hm ih =>
    have hm' : 1 ≤ m := ht.trans hm
    calc
      t ^ (m + 1 - t) = t ^ (m - t) * t := by
        rw [show m + 1 - t = m - t + 1 by omega, pow_succ]
      _ ≤ (m - 1).factorial * m := Nat.mul_le_mul ih hm
      _ = ((m - 1) + 1).factorial := by
        rw [Nat.factorial_succ, Nat.sub_add_cancel hm', Nat.mul_comm]
      _ = (m + 1 - 1).factorial := by rw [Nat.sub_add_cancel hm', Nat.add_sub_cancel]

theorem factorial_log (m t : ℕ) (ht : 1 ≤ t) (hm : t ≤ m) :
    ((m : ℝ) - t) * Real.logb 2 t ≤ Real.logb 2 (m - 1).factorial := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hbound : (t : ℝ) ^ (m - t) ≤ ((m - 1).factorial : ℝ) := by
    exact_mod_cast factorial_tail m t ht hm
  rw [← Nat.cast_sub hm, ← Real.logb_pow ht']
  exact Real.logb_le_logb_of_le (by norm_num) (pow_pos ht' _) hbound

#print axioms Andreev.Direct.factorial_tail
#print axioms Andreev.Direct.factorial_log

end Andreev.Direct
