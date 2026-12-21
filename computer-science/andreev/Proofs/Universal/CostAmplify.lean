import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Cost

theorem amplify {q k : ℕ} {a L X : ℝ} (hk : 1 ≤ k)
    (hj : 4 * (k : ℝ)^2 * Real.logb 2 q < (q : ℝ))
    (ha : 0 < a) (hl : 0 ≤ L) (hlq : L ≤ Real.logb 2 q)
    (hx : 0 ≤ X) (hc : X ≤ (k + 1 : ℝ) * a) :
    X^2 * L < (q : ℝ) * a^2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX : X ≤ 2 * (k : ℝ) * a :=
    hc.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  calc
    X^2 * L ≤ (2 * (k : ℝ) * a)^2 * L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left hx hX 2) hl
    _ ≤ (2 * (k : ℝ) * a)^2 * Real.logb 2 q :=
      mul_le_mul_of_nonneg_left hlq (sq_nonneg _)
    _ = (4 * (k : ℝ)^2 * Real.logb 2 q) * a^2 := by ring
    _ < (q : ℝ) * a^2 := mul_lt_mul_of_pos_right hj (sq_pos_of_pos ha)

theorem half_log {s q : ℕ} (hs : 4 ≤ s) (h : s ≤ 2*q) :
    Real.logb 2 s / 2 ≤ Real.logb 2 q := by
  have hq : (2 : ℝ) ≤ q := by
    have hqNat : 2 ≤ q := by omega
    exact_mod_cast hqNat
  have hs' : (0 : ℝ) < s := by
    have hsNat : 0 < s := by omega
    exact_mod_cast hsNat
  have hsq : (s : ℝ) ≤ (q : ℝ)^2 := by
    have h' : (s : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h
    calc
      (s : ℝ) ≤ 2 * (q : ℝ) := h'
      _ ≤ (q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (q : ℝ)^2 := (pow_two _).symm
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hs' hsq
  rw [Real.logb_pow (by linarith : (0 : ℝ) < q)] at hlog
  norm_num at hlog
  linarith

end Andreev.Cost

#print axioms Andreev.Cost.amplify
#print axioms Andreev.Cost.half_log
