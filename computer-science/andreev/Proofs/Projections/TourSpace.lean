import TourReadLength
import FieldOrders

namespace Andreev.Direct

theorem tour_space {m d : ℕ} (hd : 0 < d) (room : 4 * readLength d ≤ 2 ^ m) :
    ∃ r : ℕ, d ^ 2 + 1 ≤ 2 ^ r ∧ d + r + 1 + 3 < m := by
  let r := Nat.clog 2 (d ^ 2 + 1)
  have hbase : 1 < (2 : ℕ) := by decide
  have hsize : 2 ≤ d ^ 2 + 1 := Nat.succ_le_succ (pow_pos hd 2)
  have hr : 0 < r := Nat.clog_pos hbase hsize
  have hpow : 2 ^ r ≤ 2 * (d ^ 2 + 1) := by
    calc
      2 ^ r = 2 * 2 ^ r.pred := by
        rw [← pow_succ', show r.pred + 1 = r from Nat.succ_pred_eq_of_pos hr]
      _ ≤ 2 * (d ^ 2 + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hbase hsize).le
  have hroom : 2 ^ (d + r + 1 + 3) < 4 * readLength d := by
    calc
      2 ^ (d + r + 1 + 3) = (2 ^ d * 16) * 2 ^ r := by
        simp only [pow_add]
        ring
      _ ≤ (2 ^ d * 16) * (2 * (d ^ 2 + 1)) := Nat.mul_le_mul_left _ hpow
      _ = 32 * ((d ^ 2 + 1) * 2 ^ d) := by ring
      _ < 1488 * ((d ^ 2 + 1) * 2 ^ d) := by
        exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 4 * readLength d := by unfold readLength; ring
  refine ⟨r, Nat.le_pow_clog hbase _, ?_⟩
  by_contra hn
  exact (not_lt_of_ge (pow_le_pow_right' hbase.le (Nat.le_of_not_gt hn)))
    (hroom.trans_le room)

#print axioms Andreev.Direct.tour_space

end Andreev.Direct
