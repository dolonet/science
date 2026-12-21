import LogMargin

namespace Andreev.Network

open Andreev.Bit

/-- Absorb both logarithms and the difference between k and k+1. -/
theorem window_room {θ : ℝ} (pos : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ q k : ℕ, N ≤ q →
      (q : ℝ)^θ ≤ min ((k : ℝ)+1) ((q : ℝ)-k) →
      (q : ℝ)^r ≤ pointBound q k := by
  let r := min θ (1/2) / 4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N,margin⟩ := log_margin hr
  refine ⟨r, hr, max N 2, ?_⟩
  intro q k hq gap
  obtain ⟨large,two⟩ := max_le_iff.mp hq
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast two
  have one : 1 ≤ (q : ℝ) := by linarith
  have hp : 0 < (q : ℝ) := by linarith
  have hl : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq'
  have small : 4*r ≤ θ ∧ 4*r ≤ 1/2 := by
    have e : 4*r = min θ (1/2) := by dsimp [r]; ring
    rw [e]
    exact ⟨min_le_left _ _,min_le_right _ _⟩
  let a := (q : ℝ)^r * Real.logb 2 q
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one hr.le) hl
  have ha' : a ≤ a * Real.logb 2 q :=
    le_mul_of_one_le_right (zero_le_one.trans ha) hl
  have high : 2 * (a * Real.logb 2 q) ≤ (q : ℝ)^(4*r) := by
    calc
      _ = (q : ℝ)^r * (2 * (Real.logb 2 q)^2) := by dsimp [a]; ring
      _ ≤ (q : ℝ)^r * (q : ℝ)^(3*r) :=
        mul_le_mul_of_nonneg_left (margin q large) (by positivity)
      _ = _ := by rw [← Real.rpow_add hp, show r + 3*r = 4*r by ring]
  have low := (high.trans (Real.rpow_le_rpow_of_exponent_le one small.1)).trans gap
  have root := high.trans (Real.rpow_le_rpow_of_exponent_le one small.2)
  rw [← Real.sqrt_eq_rpow] at root
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp low
  apply (point_room two).mpr
  change a ≤ min (k : ℝ) (Real.sqrt q) ∧ a * Real.logb 2 q ≤ (q : ℝ)-k
  exact ⟨le_min (by linarith only [ha,ha',h₁]) (by linarith only [ha,ha',root]),
    by linarith only [ha,ha',h₂]⟩

#print axioms window_room

end Andreev.Network
