import Cutoff
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace DG29
open DG285 DG285.Plane

/-- The arithmetic test from the verifier is strictly below the
real Johnson threshold, including when a boundary is integral. -/
theorem cap_iff {q d : ℕ} (hq : 2 ≤ q) :
    strictCap q d ↔ (d : ℝ) < (1/2 : ℝ) * Real.sqrt (q / Real.logb 2 q) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have h2 : (1:ℝ) < 2 := by norm_num
  have hlog := Real.logb_pos h2 hq'
  have two : (0:ℝ) < 2 := by norm_num
  have h : strictCap q d ↔ (q : ℝ) ^ (4*d^2) < (2:ℝ)^q := by
    unfold strictCap
    norm_cast
  rw [h, ← Real.logb_lt_logb_iff h2 (pow_pos (zero_lt_one.trans hq') _) (pow_pos two _),
    Real.logb_pow (zero_lt_one.trans hq'), Real.logb_pow two, Real.logb_self_eq_one h2, mul_one]
  push_cast
  rw [show (1/2:ℝ) * Real.sqrt (q / Real.logb 2 q) = Real.sqrt (q / Real.logb 2 q) / 2 by ring,
    lt_div_iff two, Real.lt_sqrt (by positivity), lt_div_iff hlog]
  ring_nf

theorem strict_johnson {q : ℕ} (hq : 2 ≤ q) :
    IsGreatest {d : ℕ | (d : ℝ) < (1/2 : ℝ) * Real.sqrt (q / Real.logb 2 q)}
      (johnson q) :=
  ⟨(cap_iff hq).mp (maximal hq).1, fun _ hd => (maximal hq).2 _ ((cap_iff hq).mpr hd)⟩

#print axioms cap_iff
#print axioms strict_johnson
end DG29
