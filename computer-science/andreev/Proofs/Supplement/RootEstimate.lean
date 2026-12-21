import CostJohnson

namespace Andreev.Cost

/-- A logarithmic capacity bound with a square-root degree cap. -/
theorem root_estimate {s k q : ℕ} (hs : 2 ≤ s) (hsq : s ≤ q)
    (hk : (k : ℝ) ≤ Real.sqrt q + 1)
    (many : (s : ℝ) * Real.logb 2 s ≤ 2 * ((k : ℝ) + 1) * Real.logb 2 q) :
    s ^ 2 ≤ 144 * q := by
  by_cases large : s ^ 2 ≤ q
  · exact large.trans (by omega)
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsqReal : (s : ℝ) ≤ q := by exact_mod_cast hsq
  have hqReal : (q : ℝ) ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast (le_of_not_ge large)
  have hsPos : (0 : ℝ) < s := by linarith
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlogPos : 0 < Real.logb 2 (s : ℝ) := Real.logb_pos hbase (by linarith)
  have hlog : Real.logb 2 (q : ℝ) ≤ 2 * Real.logb 2 (s : ℝ) := by
    have h := Real.logb_le_logb_of_le hbase (by linarith : 0 < (q : ℝ)) hqReal
    rwa [Real.logb_pow hsPos, Nat.cast_ofNat] at h
  have hsBound : (s : ℝ) ≤ 4 * ((k : ℝ) + 1) := by
    apply (mul_le_mul_right hlogPos).mp
    calc
      (s : ℝ) * Real.logb 2 s ≤ 2 * ((k : ℝ) + 1) * Real.logb 2 q := many
      _ ≤ 2 * ((k : ℝ) + 1) * (2 * Real.logb 2 s) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * ((k : ℝ) + 1) * Real.logb 2 s := by ring
  have hroot : 1 ≤ Real.sqrt (q : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q by linarith)
  have hsRoot : (s : ℝ) ≤ 12 * Real.sqrt q := by linarith
  have hsSquared : (s : ℝ) ^ 2 ≤ 144 * (q : ℝ) := calc
    (s : ℝ) ^ 2 ≤ (12 * Real.sqrt q) ^ 2 :=
      pow_le_pow_left (by positivity : 0 ≤ (s : ℝ)) hsRoot 2
    _ = 144 * q := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      norm_num
  exact_mod_cast hsSquared

theorem root_estimate_ceil {s q : ℕ} (hs : 2 ≤ s) (hsq : s ≤ q)
    (many : (s : ℝ) * Real.logb 2 s ≤
      2 * ((↑⌈Real.sqrt (q : ℝ)⌉₊ : ℝ) + 1) * Real.logb 2 q) :
    s ^ 2 ≤ 144 * q := by
  have hk : (↑⌈Real.sqrt (q : ℝ)⌉₊ : ℝ) ≤ Real.sqrt q + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  exact root_estimate hs hsq hk many

end Andreev.Cost

#print axioms Andreev.Cost.root_estimate
#print axioms Andreev.Cost.root_estimate_ceil
