import CharacteristicFamily
import CommonFactor

namespace Andreev.Nonprime

open Andreev.Network Andreev.Bit

theorem weights (u : UniversalFamily) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {q : ℕ}, 2 ≤ q →
      (∀ s : ℕ, (s : ℝ) * Real.logb 2 q ≤
        (B : ℝ) * (((s : ℝ) + 2) * Real.logb 2 q)) ∧
      (∀ s : CircuitSize, (u.gates s : ℝ) * Real.logb 2 q ≤
        (B : ℝ) * (programScale s * Real.logb 2 q)) := by
  let B := max 1 u.constant
  have hB : 1 ≤ B := le_max_left _ _
  have hBReal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hConstant : (u.constant : ℝ) ≤ B := by
    exact_mod_cast (le_max_right 1 u.constant)
  refine ⟨B, hB, ?_⟩
  intro q hq
  have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlog : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hqReal
  constructor
  · intro s
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlog
    calc
      (s : ℝ) ≤ (s : ℝ) + 2 := by linarith
      _ = 1 * ((s : ℝ) + 2) := (one_mul _).symm
      _ ≤ (B : ℝ) * ((s : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hBReal (by positivity)
  · intro s
    rw [← mul_assoc]
    calc
      (u.gates s : ℝ) * Real.logb 2 q ≤
          ((48504000000 : ℝ) * u.gates s) * Real.logb 2 q :=
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (u.gates s)]) hlog
      _ ≤ (u.constant : ℝ) * programScale s * Real.logb 2 q := fixed_scale u s hq
      _ ≤ (B : ℝ) * programScale s * Real.logb 2 q := common_program hConstant s q hq

end Andreev.Nonprime

#print axioms Andreev.Nonprime.weights
