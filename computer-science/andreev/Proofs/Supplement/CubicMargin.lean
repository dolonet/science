import HighMargin
import FixedRoom

namespace Andreev.Bit

private theorem cubic_cap {p k : ℕ} (hp : 2 ≤ p) (hgap : p^3 - k = p^2) :
    (((p^3 : ℕ) : ℝ) - k = (p : ℝ)^2) ∧ (p : ℝ) ≤ k := by
  have hpos : 0 < p^2 := Nat.pow_pos (by omega)
  have hk : k ≤ p^3 := by omega
  have gap : ((p^3 : ℕ) : ℝ) - k = (p : ℝ)^2 := by
    rw [← Nat.cast_sub hk, hgap, Nat.cast_pow]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hquad : (p : ℝ) ≤ (p : ℝ)^2 := by nlinarith
  have hcube := mul_nonneg (sq_nonneg (p : ℝ)) (show 0 ≤ (p : ℝ) - 2 by linarith)
  refine ⟨gap, ?_⟩
  rw [Nat.cast_pow] at gap
  nlinarith only [gap, hquad, hcube]

theorem highMargin_cubic {p k : ℕ} (hp : 2 ≤ p) (hgap : p^3 - k = p^2) :
    highMargin (p^3) k = Real.sqrt p := by
  obtain ⟨gap, hcap⟩ := cubic_cap hp hgap
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := by linarith
  have hsqrt : Real.sqrt (p : ℝ) ≤ p := by
    exact Real.sqrt_le_iff.mpr ⟨hpos.le, by nlinarith⟩
  have hroot : Real.sqrt ((p^3 : ℕ) : ℝ) = (p : ℝ) * Real.sqrt p := by
    rw [Nat.cast_pow, show (p : ℝ)^3 = (p : ℝ)^2 * p by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have hratio : ((p : ℝ)^2) / ((p : ℝ) * Real.sqrt p) = Real.sqrt p := by
    apply (div_eq_iff (mul_ne_zero hpos.ne' (Real.sqrt_pos.2 hpos).ne')).2
    rw [show Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt p) =
      (p : ℝ) * (Real.sqrt p)^2 by ring, Real.sq_sqrt hpos.le, pow_two]
  rw [highMargin, gap, hroot, hratio, min_eq_right (hsqrt.trans hcap)]

theorem fixedMargin_cubic {p k : ℕ} (hp : 2 ≤ p) (hgap : p^3 - k = p^2) :
    fixedMargin p 3 k = (p : ℝ) / 3 := by
  obtain ⟨gap, hcap⟩ := cubic_cap hp hgap
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hratio : ((p : ℝ)^2) / (3 * (p : ℝ)) = (p : ℝ) / 3 := by
    apply (div_eq_iff (by positivity)).2
    ring
  have hthird : (p : ℝ) / 3 ≤ p := div_le_self hpos.le (by norm_num)
  simp only [fixedMargin, show (3 - 1) / 2 = 1 by decide, pow_one,
    Nat.cast_mul, Nat.cast_ofNat, gap, hratio, min_eq_right hthird,
    min_eq_right (hthird.trans hcap)]

end Andreev.Bit

#print axioms Andreev.Bit.highMargin_cubic
#print axioms Andreev.Bit.fixedMargin_cubic
