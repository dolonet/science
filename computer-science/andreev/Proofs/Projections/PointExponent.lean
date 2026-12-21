import WindowRoom

namespace Andreev.Cuts

open Andreev.Bit Andreev.Network

/-- A positive exponent gap absorbs the two logarithms and any fixed constant. -/
theorem point_exponent {α β C : ℝ} (pos : 0 < β) (gap : β < α) (half : α ≤ 1/2)
    (hc : 0 < C) :
    ∃ B : ℕ, ∀ q k : ℕ, B ≤ q → (q : ℝ)^α ≤ min ((k : ℝ)+1) ((q : ℝ)-k) →
      C * (q : ℝ)^β ≤ pointBound q k := by
  let r := (α - β) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have hmid : 0 < β + 3*r := by positivity
  obtain ⟨N, margin⟩ := log_margin hr
  obtain ⟨M, hM⟩ := exists_nat_gt (C ^ (3*r)⁻¹)
  refine ⟨max (max N M) 2, ?_⟩
  intro q k hq window
  obtain ⟨large, two⟩ := max_le_iff.mp hq
  obtain ⟨hN, hMq⟩ := max_le_iff.mp large
  have hqM : (M : ℝ) ≤ q := by exact_mod_cast hMq
  have hqReal : 2 ≤ (q : ℝ) := by exact_mod_cast two
  have one : 1 ≤ (q : ℝ) := by linarith
  have hp : 0 < (q : ℝ) := by linarith
  have hl : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hqReal
  have constant : C ≤ (q : ℝ)^(3*r) := by
    calc
      C = (C ^ (3*r)⁻¹)^(3*r) := (Real.rpow_inv_rpow hc.le (by positivity)).symm
      _ ≤ (q : ℝ)^(3*r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) (hM.le.trans hqM) (by positivity)
  have absorb : C * (q : ℝ)^β ≤ (q : ℝ)^(β + 3*r) := by
    rw [Real.rpow_add hp, mul_comm C]
    exact mul_le_mul_of_nonneg_left constant (by positivity)
  let a := (q : ℝ)^(β + 3*r) * Real.logb 2 q
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one hmid.le) hl
  have ha' : a ≤ a * Real.logb 2 q :=
    le_mul_of_one_le_right (zero_le_one.trans ha) hl
  have high : 2 * (a * Real.logb 2 q) ≤ (q : ℝ)^α := by
    calc
      _ = (q : ℝ)^(β + 3*r) * (2 * (Real.logb 2 q)^2) := by dsimp [a]; ring
      _ ≤ (q : ℝ)^(β + 3*r) * (q : ℝ)^(3*r) :=
        mul_le_mul_of_nonneg_left (margin q hN) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hp, show β + 3*r + 3*r = α by dsimp [r]; ring]
  have root := high.trans (Real.rpow_le_rpow_of_exponent_le one half)
  rw [← Real.sqrt_eq_rpow] at root
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (high.trans window)
  refine absorb.trans ((point_room two).mpr ?_)
  change a ≤ min (k : ℝ) (Real.sqrt q) ∧ a * Real.logb 2 q ≤ (q : ℝ)-k
  exact ⟨le_min (by linarith only [ha, ha', h₁]) (by linarith only [ha, ha', root]),
    by linarith only [ha, ha', h₂]⟩

end Andreev.Cuts

#print axioms Andreev.Cuts.point_exponent
