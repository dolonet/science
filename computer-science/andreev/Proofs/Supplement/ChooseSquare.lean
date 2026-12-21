import CostPower

namespace Andreev.Cost

theorem choose_square {A s : ℕ} (hA : 1 ≤ A) (hs : 32 * A ≤ s) :
    ∃ p : ℕ, p.Prime ∧ (A : ℝ) * (s : ℝ)^2 * Real.logb 2 s ≤ ((p^2 : ℕ) : ℝ) ∧
      ((p^2 : ℕ) : ℝ) ≤ 32*A*(s : ℝ)^2*Real.logb 2 s ∧ p^2 ≤ s^4 := by
  obtain ⟨m, hm, lower, upper, _⟩ := choose_four hA (by omega : 8 * A ≤ s)
  have hbase : 2 ≤ (2 : ℕ)^m := by
    simpa using (pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ m by omega))
  obtain ⟨p, hp, hp_lower, hp_upper⟩ := Andreev.Network.prime_order hbase
  have hpow : ((2 : ℕ)^m)^2 = 4^m := by
    calc
      ((2 : ℕ)^m)^2 = (2^2)^m := by simp only [← pow_mul, Nat.mul_comm m 2]
      _ = 4^m := by norm_num
  have square_lower : 4^m ≤ p^2 := by
    rw [← hpow]
    exact pow_le_pow_left' hp_lower 2
  have square_upper : p^2 ≤ 4 * 4^m := by
    calc
      p^2 ≤ (2 * 2^m)^2 := pow_le_pow_left' hp_upper 2
      _ = 4 * 4^m := by
        rw [mul_pow, hpow]
        norm_num
  have upper_real : ((p^2 : ℕ) : ℝ) ≤ 32*A*(s : ℝ)^2*Real.logb 2 s := by
    calc
      ((p^2 : ℕ) : ℝ) ≤ 4 * ((4^m : ℕ) : ℝ) := by exact_mod_cast square_upper
      _ ≤ 4 * (8*A*(s : ℝ)^2*Real.logb 2 s) :=
        mul_le_mul_of_nonneg_left upper (by norm_num)
      _ = _ := by ring
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have log_le : Real.logb 2 (s : ℝ) ≤ s := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hs_pos).2
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow s).le
  have scale_le : (32 : ℝ) * A ≤ s := by exact_mod_cast hs
  refine ⟨p, hp, lower.trans (by exact_mod_cast square_lower), upper_real, ?_⟩
  have cap : ((p^2 : ℕ) : ℝ) ≤ (s : ℝ)^4 := calc
    ((p^2 : ℕ) : ℝ) ≤ 32*A*(s : ℝ)^2*Real.logb 2 s := upper_real
    _ ≤ 32*A*(s : ℝ)^2*s := mul_le_mul_of_nonneg_left log_le (by positivity)
    _ ≤ (s : ℝ)*(s : ℝ)^2*s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale_le (by positivity))
        (by positivity)
    _ = (s : ℝ)^4 := by ring
  exact_mod_cast cap

#print axioms Andreev.Cost.choose_square

end Andreev.Cost
