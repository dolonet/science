import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Andreev.PowerTest

private theorem small_degree_bounds {Q d : ℕ} (hd : 0 < d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt Q) :
    2 * (d : ℝ) * Real.sqrt Q ≤ (Q : ℝ) / 50 ∧ (100 : ℝ) * d ≤ Q := by
  set x := Real.sqrt (Q : ℝ)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hxSq : x ^ 2 = (Q : ℝ) := Real.sq_sqrt (by positivity)
  have hxOne : (1 : ℝ) ≤ x := by linarith only [hdR, hsmall]
  have hxNonneg : 0 ≤ x := by linarith only [hxOne]
  have hxLeQ : x ≤ (Q : ℝ) := by
    nlinarith only [hxSq, mul_le_mul_of_nonneg_right hxOne hxNonneg]
  refine ⟨?_, hsmall.trans hxLeQ⟩
  nlinarith only [hxSq, mul_le_mul_of_nonneg_right hsmall hxNonneg]

/-- The power-test threshold when the exceptional set costs 2D success points. -/
theorem power_test_margin_double_degree {Q D S : ℕ} (hD : 0 < D)
    (hsmall : (100 : ℝ) * ((2 * D : ℕ) : ℝ) ≤ Real.sqrt Q)
    (hS : 2 * Q ≤ 3 * (S + 2 * D)) :
    (Q : ℝ) / 2 + 2 * ((2 * D : ℕ) : ℝ) * Real.sqrt Q ≤ S := by
  obtain ⟨hterm, hdegree⟩ := small_degree_bounds (d := 2 * D) (by omega) hsmall
  have hSR : 2 * (Q : ℝ) ≤ 3 * ((S : ℝ) + ((2 * D : ℕ) : ℝ)) := by
    exact_mod_cast hS
  have hQNonneg : 0 ≤ (Q : ℝ) := by positivity
  linarith only [hterm, hdegree, hSR, hQNonneg]

/-- The power-test threshold for the cubic layers with success count (2Q-2)/3. -/
theorem power_test_margin_cubic_layer {Q d S : ℕ} (hd : 0 < d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt Q) (hS : 2 * Q - 2 ≤ 3 * S)
    (hQ : 2 ≤ Q) :
    (Q : ℝ) / 2 + 2 * (d : ℝ) * Real.sqrt Q ≤ S := by
  obtain ⟨hterm, hdegree⟩ := small_degree_bounds hd hsmall
  have hSAdd : 2 * Q ≤ 3 * S + 2 := by omega
  have hSR : 2 * (Q : ℝ) ≤ 3 * (S : ℝ) + 2 := by exact_mod_cast hSAdd
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith only [hterm, hdegree, hSR, hdR]

end Andreev.PowerTest

#print axioms Andreev.PowerTest.power_test_margin_double_degree
#print axioms Andreev.PowerTest.power_test_margin_cubic_layer
