import FamilyTime

namespace Andreev.Bit

private theorem trace_log_bounds {s : ℕ} (hs : 2 ≤ s) :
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

theorem trace_real_params {s k m q D : ℕ} (hs : 2 ≤ s) (hq : q = 4^m)
    (wide : ((2*D : ℕ) : ℝ) * s ≤ min (k : ℝ) (Real.sqrt q))
    (gap : ((2*D : ℕ) : ℝ) * s * Real.logb 2 s ≤ (q : ℝ) - k) :
    D*s ≤ 2^m ∧ D*s ≤ k ∧ D*s*(Nat.log 2 s + 1) ≤ q-k := by
  have root : Real.sqrt (q : ℝ) = (2 : ℝ) ^ m := by
    rw [hq, Nat.cast_pow, show ((4 : ℕ) : ℝ) = (2 : ℝ)^2 by norm_num,
      ← pow_mul, Nat.mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]
  have scale : (D : ℝ) * s ≤ ((2 * D : ℕ) : ℝ) * s := by
    exact_mod_cast Nat.mul_le_mul_right s (show D ≤ 2 * D by omega)
  obtain ⟨cap, field⟩ := le_min_iff.mp wide
  rw [root] at field
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast scale.trans field
  · exact_mod_cast scale.trans cap
  · have fits : (D : ℝ) * s * ((Nat.log 2 s : ℝ) + 1) ≤ (q : ℝ) - k := by
      calc
        _ ≤ (D : ℝ) * s * (2 * Real.logb 2 s) :=
          mul_le_mul_of_nonneg_left (trace_log_bounds hs).2 (by positivity)
        _ = ((2 * D : ℕ) : ℝ) * s * Real.logb 2 s := by push_cast; ring
        _ ≤ _ := gap
    have sum : D * s * (Nat.log 2 s + 1) + k ≤ q := by
      exact_mod_cast (show (D : ℝ) * s * ((Nat.log 2 s : ℝ) + 1) + k ≤ q by linarith)
    omega

theorem trace_real_count {s b : ℕ} (hs : 2 ≤ s)
    (low : s*(Nat.log 2 s+1) ≤ b) (high : b ≤ 10240*(s*(Nat.log 2 s+1))) :
    (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s := by
  obtain ⟨log_le, log_ge⟩ := trace_log_bounds hs
  constructor
  · calc
      _ ≤ (s : ℝ) * ((Nat.log 2 s : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left log_le (by positivity)
      _ ≤ _ := by exact_mod_cast low
  · calc
      (b : ℝ) ≤ 10240 * ((s : ℝ) * ((Nat.log 2 s : ℝ) + 1)) := by exact_mod_cast high
      _ ≤ 10240 * ((s : ℝ) * (2 * Real.logb 2 s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_ge (by positivity)) (by norm_num)
      _ = _ := by ring

end Andreev.Bit

#print axioms Andreev.Bit.trace_real_params
#print axioms Andreev.Bit.trace_real_count
