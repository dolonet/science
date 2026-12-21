import CubeCap

namespace Andreev.Bit

theorem cube_gap (q : ℕ) (hq : 8 ≤ q) :
    (q : ℝ)^(1/3 : ℝ) ≤ min ((cubeCap q : ℝ)+1) ((q : ℝ)-cubeCap q) := by
  let y := (q : ℝ) ^ (1 / 3 : ℝ)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hc : y ^ (3 : ℕ) = (q : ℝ) := by
    have hq0 : 0 ≤ (q : ℝ) := by positivity
    calc
      y ^ (3 : ℕ) = (q : ℝ) ^ ((1 / 3 : ℝ) * (3 : ℝ)) := by
        rw [Real.rpow_mul hq0, ← Real.rpow_natCast]
        rfl
      _ = (q : ℝ) := by norm_num
  have hq8 : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hy2 : 2 ≤ y := by
    by_contra! h
    have hfactor : 0 < y ^ 2 + 2 * y + 4 := by positivity
    nlinarith [mul_pos (sub_pos.mpr h) hfactor]
  have hfactor : 0 ≤ y * (y - 2) * (y + 2) :=
    mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy2)) (by positivity)
  have hroom : 2 * y + 1 ≤ q := by nlinarith
  have hceil : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
  have hsub : ⌈y⌉₊ ≤ q := Nat.ceil_le.mpr (by linarith only [hroom, hy])
  have hcap : (cubeCap q : ℝ) = (q : ℝ) - ⌈y⌉₊ := Nat.cast_sub hsub
  change y ≤ min ((cubeCap q : ℝ) + 1) ((q : ℝ) - cubeCap q)
  rw [hcap, le_min_iff]
  constructor
  · linarith only [hroom, hceil]
  · linarith only [Nat.le_ceil y]

#print axioms Andreev.Bit.cube_gap

end Andreev.Bit
