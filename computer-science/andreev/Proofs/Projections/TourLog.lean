import TourParameters
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Direct

theorem tour_log {M q : ℕ} (hm : 2 ≤ M) (h : q ≤ 2^42*M^2*(Nat.clog 2 M)^5) :
    (q : ℝ) ≤ 2^47*(M : ℝ)^2*(Real.logb 2 M)^5 := by
  let d := Nat.clog 2 M
  have hd : 0 < d := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hm
  have hmReal : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have base : 1 < (2 : ℝ) := by norm_num
  have power : (2 : ℝ)^d.pred ≤ M := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) hm).le
  have predBound := Real.logb_le_logb_of_le base (by positivity) power
  rw [Real.logb_pow (by norm_num : (0 : ℝ) < 2)] at predBound
  have logTwo := Real.logb_self_eq_one base
  rw [logTwo, mul_one] at predBound
  have oneBound : 1 ≤ Real.logb 2 M := by
    rw [← logTwo]
    exact Real.logb_le_logb_of_le base (by norm_num) hmReal
  have succPred : (d.pred : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast Nat.succ_pred_eq_of_pos hd
  have dBound : (d : ℝ) ≤ 2 * Real.logb 2 M := calc
    (d : ℝ) ≤ Real.logb 2 M + 1 := by rw [← succPred]; linarith
    _ ≤ 2 * Real.logb 2 M := by linarith
  calc
    (q : ℝ) ≤ 2^42*(M : ℝ)^2*(d : ℝ)^5 := by exact_mod_cast h
    _ ≤ 2^42*(M : ℝ)^2*(2 * Real.logb 2 M)^5 := by gcongr
    _ = 2^47*(M : ℝ)^2*(Real.logb 2 M)^5 := by ring

end Andreev.Direct

#print axioms Andreev.Direct.tour_log
