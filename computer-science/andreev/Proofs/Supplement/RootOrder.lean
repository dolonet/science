import CostPower

namespace Andreev.Cost

/-- A field order with a square-root cap and enough unused degrees for the trace. -/
theorem root_order (C s : ℕ) (hs : 2 ≤ s) :
    ∃ m : ℕ, 0 < m ∧ 4^m ≤ 4*(C+2)^2*s^2 ∧ s ≤ 4^m ∧ 2^m < 4^m ∧
      ⌈Real.sqrt ((4^m : ℕ) : ℝ)⌉₊ = 2^m ∧
      (C : ℝ)*s ≤ min ((2^m : ℕ) : ℝ) (Real.sqrt ((4^m : ℕ) : ℝ)) ∧
      (C : ℝ)*s*Real.logb 2 s ≤ ((4^m : ℕ) : ℝ) - ((2^m : ℕ) : ℝ) := by
  let target := (C + 2) * s
  let m := Nat.clog 2 target
  have two_target : 2 * s ≤ target := Nat.mul_le_mul_right s (by omega)
  have target_ge : 2 ≤ target := by omega
  have base_gt : 1 < (2 : ℕ) := by decide
  have hm : 0 < m := Nat.clog_pos base_gt target_ge
  have lower : target ≤ 2^m := Nat.le_pow_clog base_gt target
  have upper : 2^m ≤ 2 * target := by
    calc
      2^m = 2 * 2^m.pred := by
        rw [← pow_succ', show m.pred + 1 = m from Nat.succ_pred_eq_of_pos hm]
      _ ≤ 2 * target := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self base_gt target_ge).le
  have square : (4 : ℕ)^m = (2^m)^2 := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
  have order_upper : (4 : ℕ)^m ≤ 4*(C+2)^2*s^2 := by
    calc
      (4 : ℕ)^m = (2^m)^2 := square
      _ ≤ (2 * target)^2 := Nat.pow_le_pow_left upper 2
      _ = 4*(C+2)^2*s^2 := by dsimp [target]; ring
  have s_lt_root : s < 2^m := by omega
  have root_lt_order : (2 : ℕ)^m < 4^m := by rw [square, pow_two]; nlinarith
  have square_real : (((4 : ℕ)^m : ℕ) : ℝ) = (((2^m : ℕ) : ℝ))^2 := by
    exact_mod_cast square
  have root : Real.sqrt ((4^m : ℕ) : ℝ) = ((2^m : ℕ) : ℝ) := by
    rw [square_real, Real.sqrt_sq (Nat.cast_nonneg _)]
  have Cs_le : (C : ℝ)*s ≤ ((2^m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right s (show C ≤ C + 2 by omega)).trans lower
  have s_le : (s : ℝ) ≤ ((2^m : ℕ) : ℝ) - 1 := by
    have h : (s : ℝ) + 1 ≤ ((2^m : ℕ) : ℝ) := by exact_mod_cast s_lt_root
    linarith
  have log_le : Real.logb 2 (s : ℝ) ≤ s := by
    have hs_pow : (s : ℝ) ≤ (2 : ℝ)^s := by exact_mod_cast (Nat.lt_two_pow s).le
    have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs_pos hs_pow
    rwa [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  refine ⟨m, hm, order_upper, (s_lt_root.trans root_lt_order).le, root_lt_order, ?_, ?_, ?_⟩
  · rw [root, Nat.ceil_natCast]
  · rwa [root, min_self]
  · calc
      (C : ℝ)*s*Real.logb 2 s ≤ (C : ℝ)*s*s :=
        mul_le_mul_of_nonneg_left log_le (by positivity)
      _ ≤ ((2^m : ℕ) : ℝ)*s := mul_le_mul_of_nonneg_right Cs_le (by positivity)
      _ ≤ ((2^m : ℕ) : ℝ)*(((2^m : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left s_le (by positivity)
      _ = ((4^m : ℕ) : ℝ) - ((2^m : ℕ) : ℝ) := by rw [square_real]; ring

end Andreev.Cost

#print axioms Andreev.Cost.root_order
