import HighMargin

namespace Andreev.Nonprime

open Andreev.Bit

theorem nine_tenths {q : ℕ} (hq : 2 ≤ q) :
    Real.sqrt q / 10 ≤ highMargin q (9*q/10) := by
  have lower : q ≤ 10 * (9*q/10) := by omega
  have upper : 10 * (9*q/10) ≤ 9 * q := by omega
  have lowerReal : (q : ℝ) ≤ 10 * ((9*q/10 : ℕ) : ℝ) := by exact_mod_cast lower
  have upperReal : 10 * ((9*q/10 : ℕ) : ℝ) ≤ 9 * (q : ℝ) := by exact_mod_cast upper
  have one : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have positive : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 (by linarith)
  unfold highMargin
  refine le_min ?_ ((le_div_iff positive).2 ?_)
  · have sqrtBound : Real.sqrt (q : ℝ) ≤ q := (Real.sqrt_le_iff).2
      ⟨Nat.cast_nonneg q, by nlinarith⟩
    linarith
  · rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg q)]
    linarith

end Andreev.Nonprime

#print axioms Andreev.Nonprime.nine_tenths
