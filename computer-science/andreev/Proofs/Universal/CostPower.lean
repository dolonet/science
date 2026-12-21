import FieldOrders
import FamilyTime

namespace Andreev.Cost

private theorem log_bounds {s : ℕ} (hs : 2 ≤ s) :
    Real.logb 2 (s : ℝ) ≤ (Nat.log 2 s : ℝ) + 1 ∧
      (Nat.log 2 s : ℝ) + 1 ≤ 2 * Real.logb 2 (s : ℝ) := by
  have two_le : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have one_le : 1 ≤ Real.logb 2 (s : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) two_le
  have lower : (2 : ℝ) ^ Nat.log 2 s ≤ s := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)
  have upper : (s : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 s + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have log_lower := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 s) lower
  have log_upper := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (s : ℝ)) upper
  rw [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at log_lower log_upper
  push_cast at log_upper
  exact ⟨log_upper, by linarith⟩

theorem choose_four {A s : ℕ} (hA : 1 ≤ A) (hs : 8 * A ≤ s) :
    ∃ m : ℕ, 0 < m ∧
      (A : ℝ) * (s : ℝ)^2 * Real.logb 2 s ≤ ((4^m : ℕ) : ℝ) ∧
      ((4^m : ℕ) : ℝ) ≤ 8*A*(s : ℝ)^2*Real.logb 2 s ∧ 4^m ≤ s^4 := by
  have hs_two : 2 ≤ s := by omega
  have hs_pos : 0 < s := by omega
  let L := Nat.log 2 s + 1
  let target := A * s^2 * L
  have hL : L ≤ s :=
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hs_pos.ne' (Nat.lt_two_pow s))
  have hL_pos : 0 < L := Nat.succ_pos _
  have htarget : 2 ≤ target := by
    have hs_sq : s ≤ s^2 := by
      simpa only [pow_two] using Nat.le_mul_of_pos_right s hs_pos
    exact hs_two.trans (hs_sq.trans ((Nat.le_mul_of_pos_left _ hA).trans
      (Nat.le_mul_of_pos_right _ hL_pos)))
  let m := Nat.clog 4 target
  have hb : 1 < (4 : ℕ) := by decide
  have hm : 0 < m := Nat.clog_pos hb htarget
  have hlow : target ≤ 4^m := Nat.le_pow_clog hb target
  have hupp : 4^m ≤ 4 * target := by
    calc
      4^m = 4 * 4^m.pred := by
        rw [← pow_succ', show m.pred + 1 = m from Nat.succ_pred_eq_of_pos hm]
      _ ≤ 4 * target := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hb htarget).le
  obtain ⟨log_le, le_log⟩ := log_bounds hs_two
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · calc
      (A : ℝ) * (s : ℝ)^2 * Real.logb 2 s
          ≤ (A : ℝ) * (s : ℝ)^2 * ((Nat.log 2 s : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left log_le (by positivity)
      _ = (target : ℝ) := by simp [target, L]
      _ ≤ ((4^m : ℕ) : ℝ) := by exact_mod_cast hlow
  · calc
      ((4^m : ℕ) : ℝ) ≤ (4 : ℝ) * (target : ℝ) := by exact_mod_cast hupp
      _ = 4 * (A : ℝ) * (s : ℝ)^2 * ((Nat.log 2 s : ℝ) + 1) := by
        simp [target, L, mul_assoc]
      _ ≤ 4 * (A : ℝ) * (s : ℝ)^2 * (2 * Real.logb 2 s) :=
        mul_le_mul_of_nonneg_left le_log (by positivity)
      _ = 8 * (A : ℝ) * (s : ℝ)^2 * Real.logb 2 s := by ring
  · calc
      4^m ≤ 4 * target := hupp
      _ = (4 * A) * s^2 * L := by dsimp [target]; ring
      _ ≤ s * s^2 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (show 4 * A ≤ s by omega)) hL
      _ = s^4 := by ring

#print axioms Andreev.Cost.choose_four

end Andreev.Cost
