import CostJohnson

namespace Andreev.Direct

theorem leading_constant {δ m q d L H : ℝ} (hd : 0 < δ) (small : δ ≤ 1/4)
    (hm : 0 < m) (hq : 0 < q) (hl : 0 < L) (hh : 0 < H)
    (size : 2+δ ≤ δ*m) (loss : H ≤ (2+δ)*L)
    (support : (1-δ)*m*L ≤ (d+1)*H) (cap : 4*d^2*H < q) :
    (2-10*δ)*m^2*L ≤ q := by
  have hbound : (1-2*δ)*m*L ≤ d*H := by
    linarith only [mul_le_mul_of_nonneg_right size hl.le, loss, support]
  have hnonneg : 0 ≤ (1-2*δ)*m*L :=
    mul_nonneg (mul_nonneg (by linarith only [small]) hm.le) hl.le
  have hsquare := pow_le_pow_left hnonneg hbound 2
  have hcoeff : (2-10*δ)*(2+δ) ≤ 4*(1-2*δ)^2 := by
    nlinarith only [hd, sq_nonneg δ]
  have hcancel : 0 < (2+δ)*L := mul_pos (by linarith only [hd]) hl
  apply (mul_le_mul_right hcancel).mp
  calc
    (2-10*δ)*m^2*L * ((2+δ)*L) = ((2-10*δ)*(2+δ)) * (m*L)^2 := by ring
    _ ≤ (4*(1-2*δ)^2) * (m*L)^2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = 4*((1-2*δ)*m*L)^2 := by ring
    _ ≤ 4*(d*H)^2 := mul_le_mul_of_nonneg_left hsquare (by norm_num)
    _ = (4*d^2*H)*H := by ring
    _ ≤ q*H := mul_le_mul_of_nonneg_right cap.le hh.le
    _ ≤ q*((2+δ)*L) := mul_le_mul_of_nonneg_left loss hq.le

end Andreev.Direct

#print axioms Andreev.Direct.leading_constant
