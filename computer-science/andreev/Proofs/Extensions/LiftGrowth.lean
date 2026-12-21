import LiftData

namespace Andreev.Nonprime

theorem grow {B L : ℝ} (hb : 1 ≤ B) (hl : 0 ≤ L) :
    2^70 * (B*L) ≤ 2^70 * B^3 * L := by
  have hb2 : 1 ≤ B^2 := by nlinarith [sq_nonneg (B - 1)]
  calc
    2^70 * (B*L) ≤ 2^70 * (B*L) * B^2 :=
      le_mul_of_one_le_right (by positivity) hb2
    _ = 2^70 * B^3 * L := by ring

theorem grow_min {B L U : ℝ} (hb : 1 ≤ B) (hl : 0 ≤ L) (hu : 0 ≤ U) :
    2^70 * (B*L) * min ((B*L)^2) U ≤ 2^70 * B^3 * L * min (L^2) U := by
  have hb2 : 1 ≤ B^2 := by nlinarith [sq_nonneg (B - 1)]
  have scale : min ((B*L)^2) U ≤ B^2 * min (L^2) U := by
    rw [mul_pow, mul_min_of_nonneg _ _ (sq_nonneg B)]
    exact min_le_min le_rfl (le_mul_of_one_le_left hu hb2)
  calc
    2^70 * (B*L) * min ((B*L)^2) U ≤ 2^70 * (B*L) * (B^2 * min (L^2) U) :=
      mul_le_mul_of_nonneg_left scale (by positivity)
    _ = 2^70 * B^3 * L * min (L^2) U := by ring

#print axioms Andreev.Nonprime.grow
#print axioms Andreev.Nonprime.grow_min

end Andreev.Nonprime
