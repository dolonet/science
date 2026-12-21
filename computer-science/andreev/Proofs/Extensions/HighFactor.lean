import CommonFactor

namespace Andreev.Bit

open Andreev.Network

theorem high_factor (u : UniversalFamily) :
    ∃ C : ℕ, 0 < C ∧ ∀ {q : ℕ}, 2 ≤ q →
      (∀ s : ℕ, (194016000000 : ℝ) * s * Real.logb 2 q ≤
        (C : ℝ) * ((s : ℝ) + 2) * Real.logb 2 q) ∧
      ∀ s : CircuitSize, 4 * (u.constant : ℝ) * programScale s * Real.logb 2 q ≤
        (C : ℝ) * programScale s * Real.logb 2 q := by
  let C := max (4 * u.constant) 194016000000
  have hfixed : 194016000000 ≤ C := le_max_right _ _
  have hfixedReal : (194016000000 : ℝ) ≤ C := by exact_mod_cast hfixed
  have hconstant : 4 * (u.constant : ℝ) ≤ C := by
    exact_mod_cast (le_max_left (4 * u.constant) 194016000000)
  refine ⟨C, lt_of_lt_of_le (by decide) hfixed, ?_⟩
  intro q hq
  have hlog : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq))
  refine ⟨fun s => mul_le_mul_of_nonneg_right ?_ hlog, fun s => ?_⟩
  · exact mul_le_mul hfixedReal (by linarith) (Nat.cast_nonneg s) (Nat.cast_nonneg C)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconstant (programScale_nonneg s)) hlog

#print axioms Andreev.Bit.high_factor

end Andreev.Bit
