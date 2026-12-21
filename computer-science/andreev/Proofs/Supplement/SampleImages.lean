import SampleFieldData

namespace Andreev.SampleField

open Polynomial

private def hVal (t : F) : F := 18 * (t^3 - 3*t + 1)
private def gVal (t : F) : F := -(t^3 - 12*t + 8)
private def zVal (t : F) : F :=
  15 + 8*t - 11*t^2 - 6*t^3 + 3*t^4 - 4*t^5 - 3*t^6
private def tiltedVal (t : F) : F :=
  3 * hVal t * (hVal t * gVal t) + 21 * gVal t +
    (t-3)*(t-15)*(t-10)*(4-2*t^5-7*t^6)

private theorem eval_hVal (t : F) : H.eval t = hVal t := by
  rw [eval_H, show (19 : F)⁻¹ = 18 by decide]
  rfl

private theorem eval_gVal (t : F) : G.eval t = gVal t := eval_G t

private theorem hVal_ne_zero : ∀ t : F, hVal t ≠ 0 := by decide
private theorem gVal_ne_zero : ∀ t : F, gVal t ≠ 0 := by decide

theorem H_ne_zero (t : F) : H.eval t ≠ 0 := eval_hVal t ▸ hVal_ne_zero t
theorem G_ne_zero (t : F) : G.eval t ≠ 0 := eval_gVal t ▸ gVal_ne_zero t

private theorem eval_zVal (t : F) : Z.eval t = zVal t := by
  simp [Z, zVal]

private theorem eval_tiltedVal (t : F) : tilted.eval t = tiltedVal t := by
  simp [tilted, second, correction, W, tiltedVal, eval_hVal, eval_gVal,
    show (3 : F)⁻¹ = 21 by decide]

theorem Z_image : Finset.univ.image (fun t : F => Z.eval t / H.eval t) = good \ {1,2} := by
  simp only [eval_zVal, eval_hVal]
  decide

theorem tilted_image :
    Finset.univ.image (fun t : F => tilted.eval t / W.eval t) = good \ {1} := by
  simp only [eval_tiltedVal, W, eval_mul, eval_hVal, eval_gVal]
  decide

#print axioms Andreev.SampleField.H_ne_zero
#print axioms Andreev.SampleField.G_ne_zero
#print axioms Andreev.SampleField.Z_image
#print axioms Andreev.SampleField.tilted_image

end Andreev.SampleField
