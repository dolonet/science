import CostJohnson

namespace Andreev.Cost

theorem volume_lt {s R M : ℕ} (hs : 2 ≤ s) (hR : 0 < R) (hM : 0 < M)
    (large : (s : ℝ) * Real.logb 2 s ≤ 2 * (Real.logb 2 M - Real.logb 2 R)) :
    R < M := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hs' : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hg := mul_pos ((by norm_num : (0 : ℝ) < 1).trans hs') (Real.logb_pos hb hs')
  have hlog : Real.logb 2 R < Real.logb 2 M := by linarith only [hg, large]
  exact_mod_cast (Real.logb_lt_logb_iff hb (by exact_mod_cast hR)
    (by exact_mod_cast hM)).mp hlog

theorem power_width {s W R M d C : ℕ} (hs : 2 ≤ s) (hR : 0 < R)
    (hC : 0 < C) (hM : 0 < M) (hd : d ≤ C * s)
    (large : (s : ℝ) * Real.logb 2 s ≤ 2 * (Real.logb 2 M - Real.logb 2 R))
    (h : R * W^d ≥ M) : s ≤ W^(2*C) := by
  have hRM := volume_lt hs hR hM large
  have hd0 : d ≠ 0 := by
    intro he
    simp [he] at h
    exact hRM.not_le h
  have hW : 0 < W := by
    by_contra he
    have hW0 : W = 0 := by omega
    simp [hW0, zero_pow hd0, hM.not_le] at h
  have hb : (1 : ℝ) < 2 := by norm_num
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hC' : 0 ≤ (C : ℝ) := by exact_mod_cast hC.le
  have h' : (M : ℝ) ≤ (R : ℝ) * (W : ℝ)^d := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (b := 2) hb hM' h'
  rw [Real.logb_mul hR'.ne' (pow_pos hW' d).ne', Real.logb_pow hW'] at hlog
  have hd' : (d : ℝ) ≤ (C : ℝ) * (s : ℝ) := by exact_mod_cast hd
  have hWlog : 0 ≤ Real.logb 2 W :=
    Real.logb_nonneg hb (by exact_mod_cast (show 1 ≤ W from hW))
  have hscale := mul_le_mul hd' (le_refl (Real.logb 2 W)) hWlog (mul_nonneg hC' hs'.le)
  have hcancel : (s : ℝ) * Real.logb 2 s ≤ (s : ℝ) * ((2 * (C : ℝ)) * Real.logb 2 W) := by
    linarith only [large, hlog, hscale]
  have hfinal : Real.logb 2 s ≤ Real.logb 2 ((W : ℝ)^(2*C)) := by
    rw [Real.logb_pow hW']
    push_cast
    exact le_of_mul_le_mul_left hcancel hs'
  exact_mod_cast (Real.logb_le_logb hb hs' (pow_pos hW' _)).mp hfinal

#print axioms Andreev.Cost.volume_lt
#print axioms Andreev.Cost.power_width

end Andreev.Cost
