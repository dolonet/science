import FixedRoom

namespace Andreev.Bit

theorem fixed_even {p h : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) (he : Even h) :
    ((p^((h-1)/2) : ℕ) : ℝ) = Real.sqrt ((p^h : ℕ) : ℝ) / p := by
  obtain ⟨k, hk⟩ := he
  have hexp : h = ((h - 1) / 2 + 1) * 2 := by omega
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  push_cast
  calc
    (p : ℝ)^((h-1)/2) = ((p : ℝ)^((h-1)/2) * p) / p :=
      (mul_div_cancel_right₀ _ hp0).symm
    _ = Real.sqrt ((p : ℝ)^h) / p := by
      have hpow : (p : ℝ)^h = ((p : ℝ)^((h-1)/2 + 1))^2 := by
        rw [← pow_mul]
        exact congrArg (fun n : ℕ => (p : ℝ)^n) hexp
      rw [hpow, Real.sqrt_sq (by positivity), pow_succ]

theorem fixed_odd {p h : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) (ho : Odd h) :
    ((p^((h-1)/2) : ℕ) : ℝ) = Real.sqrt (((p^h : ℕ) : ℝ) / p) := by
  obtain ⟨k, hk⟩ := ho
  have hexp : h = (h - 1) / 2 * 2 + 1 := by omega
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpow : (p : ℝ)^h = ((p : ℝ)^((h-1)/2))^2 * p := by
    rw [← pow_mul, ← pow_succ]
    exact congrArg (fun n : ℕ => (p : ℝ)^n) hexp
  push_cast
  rw [hpow, mul_div_cancel_right₀ _ hp0, Real.sqrt_sq (by positivity)]

theorem fixed_lower {p h : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) :
    Real.sqrt ((p^h : ℕ) : ℝ) / p ≤ ((p^((h-1)/2) : ℕ) : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by positivity
  push_cast
  apply (div_le_iff hp0).mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [← pow_succ, ← pow_mul]
  have hpow : p^h ≤ p^(((h-1)/2 + 1) * 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hpow

end Andreev.Bit

#print axioms Andreev.Bit.fixed_even
#print axioms Andreev.Bit.fixed_odd
#print axioms Andreev.Bit.fixed_lower
