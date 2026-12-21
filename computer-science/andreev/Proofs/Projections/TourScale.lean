import TourReadLength
import FieldOrders

namespace Andreev.Direct

theorem tour_scale {M d : ℕ} (hm : 2 ≤ M) (hd : 0 < d) (width : M ≤ 2 ^ d) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 25 * d ∧
      2 ^ 40 * M ^ 2 * d ^ 5 ≤ 4 ^ m ∧ 4 ^ m ≤ 2 ^ 42 * M ^ 2 * d ^ 5 := by
  let a := 2 ^ 40 * M ^ 2 * d ^ 5
  have ha : 2 ≤ a := by
    calc
      2 ≤ 2 ^ 40 := by decide
      _ ≤ a := (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < M) _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hd _))
  have ha_upper : a ≤ 4 ^ (25 * d) := by
    calc
      a ≤ 2 ^ 40 * (2 ^ d : ℕ) ^ 2 * (2 ^ d : ℕ) ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_le_pow_left' width 2))
          (pow_le_pow_left' (Nat.lt_two_pow d).le 5)
      _ = 2 ^ (40 + 7 * d) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (2 * (25 * d)) := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega)
      _ = 4 ^ (25 * d) := by rw [pow_mul]; rfl
  have hb : 1 < (4 : ℕ) := by decide
  have hm_pos := Nat.clog_pos hb ha
  refine ⟨Nat.clog 4 a, hm_pos, (Nat.le_pow_iff_clog_le hb).mp ha_upper,
    Nat.le_pow_clog hb a, ?_⟩
  calc
    4 ^ Nat.clog 4 a = 4 * 4 ^ (Nat.clog 4 a).pred := by
      rw [← pow_succ', show (Nat.clog 4 a).pred + 1 = Nat.clog 4 a from
        Nat.succ_pred_eq_of_pos hm_pos]
    _ ≤ 4 * a := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hb ha).le
    _ = 2 ^ 42 * M ^ 2 * d ^ 5 := by
      dsimp [a]
      rw [← mul_assoc, ← mul_assoc]
      rfl

#print axioms Andreev.Direct.tour_scale

end Andreev.Direct
