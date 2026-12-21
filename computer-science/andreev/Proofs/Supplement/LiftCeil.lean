import LiftRoots
import CubeGap

open Andreev.Bit

namespace Andreev.Nonprime

theorem ceil_room {q : ℕ} (hq : 8 ≤ q) :
    root 3 q ≤ (cubeCap q : ℝ) ∧ root 3 q ≤ (q : ℝ) - cubeCap q := by
  let y := root 3 q
  have hy : 0 ≤ y := root_nonneg 3 q
  have hc : y ^ 3 = (q : ℝ) := root_pow q (by decide)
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
  have hcap : (cubeCap q : ℝ) = (q : ℝ) - ⌈y⌉₊ := by
    simpa only [cubeCap, y, root, Nat.cast_ofNat] using Nat.cast_sub hsub (R := ℝ)
  change y ≤ (cubeCap q : ℝ) ∧ y ≤ (q : ℝ) - cubeCap q
  rw [hcap]
  exact ⟨by linarith only [hroom, hceil], by linarith only [Nat.le_ceil y]⟩

#print axioms Andreev.Nonprime.ceil_room

end Andreev.Nonprime
