import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace Andreev.ListWidth

/-- A polynomial field size divided by the number of accepting OR inputs tends to zero. -/
theorem decay (C d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, q ≤ C * n ^ d →
      (q : ℝ) / ((2 : ℝ) ^ n - 1) ≤ ε := by
  have hlim : Tendsto (fun n : ℕ => (2 * (C : ℝ)) * ((n : ℝ) ^ d / 2 ^ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
        (2 * (C : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds he))
  refine ⟨max M 1, fun n hn q hq => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right M 1) hn
  have htwo : (2 : ℝ) ≤ 2 ^ n := by
    simpa only [pow_one] using pow_le_pow_right (by norm_num : (1 : ℝ) ≤ 2) hn1
  have hpower : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  have hhalf : (2 : ℝ) ^ n / 2 ≤ 2 ^ n - 1 := by linarith
  have hqReal : (q : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ d := by exact_mod_cast hq
  calc
    (q : ℝ) / ((2 : ℝ) ^ n - 1) ≤ (q : ℝ) / (2 ^ n / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (half_pos hpower) hhalf
    _ = 2 * (q : ℝ) / 2 ^ n := by rw [div_div_eq_mul_div, mul_comm (q : ℝ)]
    _ ≤ (2 * (C : ℝ)) * ((n : ℝ) ^ d / 2 ^ n) := by
      rw [← mul_div_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqReal (by norm_num))
        hpower.le
    _ ≤ ε := le_of_lt (hM n (le_trans (le_max_left M 1) hn))

end Andreev.ListWidth

#print axioms Andreev.ListWidth.decay
