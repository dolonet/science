import FamilyTime
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Cost

/-- A field order in the stated interval has room for degree, data and switches. -/
theorem sufficient_space {C s q : ℕ} (hs : 2 ≤ s)
    (low : (32 : ℝ) * (C + 1 : ℝ)^2 * s^2 * Real.logb 2 s ≤ q)
    (high : q ≤ s^4) :
    2 ≤ q ∧
    4 * ((C : ℝ) * s)^2 * Real.logb 2 q < q ∧
    (C : ℝ) * s ≤ Real.sqrt q ∧
    (C : ℝ) * s * Real.logb 2 s ≤ (q : ℝ) / 2 := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsPos : (0 : ℝ) < s := by linarith
  have hC : (0 : ℝ) ≤ C := by positivity
  have hLog : 1 ≤ Real.logb 2 (s : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hsR
  let m : ℝ := (C + 1 : ℝ)^2 * s^2
  have hm : 1 ≤ m := by
    dsimp [m]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith only [hC, sq_nonneg (C : ℝ)]) (by nlinarith)
  have hmLog : 1 ≤ m * Real.logb 2 (s : ℝ) :=
    one_le_mul_of_one_le_of_one_le hm hLog
  have hlow : 32 * (m * Real.logb 2 (s : ℝ)) ≤ (q : ℝ) := by
    simpa only [m, mul_assoc] using low
  have hqR : (2 : ℝ) ≤ q := by linarith
  have hqPos : (0 : ℝ) < q := by linarith
  have hhigh : (q : ℝ) ≤ (s : ℝ)^4 := by exact_mod_cast high
  have hLogQ : Real.logb 2 (q : ℝ) ≤ 4 * Real.logb 2 (s : ℝ) := by
    calc
      Real.logb 2 (q : ℝ) ≤ Real.logb 2 ((s : ℝ)^4) :=
        Real.logb_le_logb_of_le (by norm_num) hqPos hhigh
      _ = 4 * Real.logb 2 (s : ℝ) := by
        rw [Real.logb_pow hsPos]
        norm_num
  have hSq : ((C : ℝ) * s)^2 ≤ m := by
    dsimp [m]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hC]) (sq_nonneg _)
  have hLinear : (C : ℝ) * s ≤ m := by
    dsimp [m]
    exact mul_le_mul (by nlinarith) (by nlinarith) hsPos.le (sq_nonneg _)
  have hm_le : m ≤ m * Real.logb 2 (s : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLog (by linarith : 0 ≤ m)
  refine ⟨by exact_mod_cast hqR, ?_, ?_, ?_⟩
  · calc
      4 * ((C : ℝ) * s)^2 * Real.logb 2 q ≤
          4 * ((C : ℝ) * s)^2 * (4 * Real.logb 2 s) :=
        mul_le_mul_of_nonneg_left hLogQ (by positivity)
      _ = 16 * (((C : ℝ) * s)^2 * Real.logb 2 s) := by ring
      _ ≤ 16 * (m * Real.logb 2 s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq (by linarith))
          (by norm_num)
      _ < q := by linarith
  · apply Real.le_sqrt_of_sq_le
    linarith
  · calc
      (C : ℝ) * s * Real.logb 2 s ≤ m * Real.logb 2 s :=
        mul_le_mul_of_nonneg_right hLinear (by linarith)
      _ ≤ (q : ℝ) / 2 := by linarith

#print axioms Andreev.Cost.sufficient_space

end Andreev.Cost
