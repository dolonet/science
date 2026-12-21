import DicksonLists
import Mathlib.Algebra.Polynomial.Derivative

namespace Andreev.SampleField

open Polynomial

abbrev F := ZMod 31
instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

noncomputable def H : Polynomial F := C (19 : F)⁻¹ * (X^3 - 3*X + 1)
noncomputable def G : Polynomial F := -(X^3 - 12*X + 8)
noncomputable def W : Polynomial F := H * G
noncomputable def Z : Polynomial F := 15 + 8*X - 11*X^2 - 6*X^3 + 3*X^4 - 4*X^5 - 3*X^6
noncomputable def first : Polynomial F := 3*W + C (3 : F)⁻¹ * W
noncomputable def second : Polynomial F := 3*H*W + C (3 : F)⁻¹ * G
noncomputable def correction : Polynomial F := (X-3)*(X-15)*(X-10)*(4-2*X^5-7*X^6)
noncomputable def tilted : Polynomial F := second + correction
def good : Finset F := {1,-1,2,-2,3,-3,6,-6,7,-7,12,-12,13,-13,15,-15}

theorem eval_H (t : F) : H.eval t = (19 : F)⁻¹ * (t^3 - 3*t + 1) := by
  simp [H]

theorem eval_G (t : F) : G.eval t = -(t^3 - 12*t + 8) := by
  simp [G]

#print axioms eval_H
#print axioms eval_G

end Andreev.SampleField
