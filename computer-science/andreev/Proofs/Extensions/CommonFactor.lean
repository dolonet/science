import Pointwise

namespace Andreev.Bit

open Andreev.Network

theorem common_factor (u : UniversalFamily) :
    ∃ C : ℕ, 0 < C ∧ ∀ {s q : ℕ}, 2 ≤ q →
      (48504000000 : ℝ) * s * Real.logb 2 q ≤
        (C : ℝ) * ((s : ℝ) + 2) * Real.logb 2 q ∧
      (u.constant : ℝ) ≤ C ∧ (48504000000 : ℝ) ≤ C := by
  let C := max u.constant 48504000000
  have hc : 48504000000 ≤ C := le_max_right _ _
  have hconstant : (u.constant : ℝ) ≤ C := by
    exact_mod_cast (le_max_left u.constant 48504000000)
  have hfixed : (48504000000 : ℝ) ≤ C := by exact_mod_cast hc
  refine ⟨C, lt_of_lt_of_le (by decide) hc, ?_⟩
  intro s q hq
  have hlog : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq))
  refine ⟨mul_le_mul_of_nonneg_right ?_ hlog, hconstant, hfixed⟩
  exact mul_le_mul hfixed (by linarith) (Nat.cast_nonneg s) (Nat.cast_nonneg C)

lemma common_program {u : UniversalFamily} {C : ℕ} (h : (u.constant : ℝ) ≤ C)
    (s : CircuitSize) (q : ℕ) (hq : 2 ≤ q) :
    (u.constant : ℝ) * programScale s * Real.logb 2 q ≤
      (C : ℝ) * programScale s * Real.logb 2 q := by
  have hlog : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (programScale_nonneg s)) hlog

#print axioms Andreev.Bit.common_factor
#print axioms Andreev.Bit.common_program

end Andreev.Bit
