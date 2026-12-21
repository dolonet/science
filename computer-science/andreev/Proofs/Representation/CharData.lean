import CubicCharacter
import OrientedTime

namespace Andreev.Bit

open Multiplicative

variable {E : Type} [Field E]

def Cube (a : E) : Prop := ∃ y : E, a = y ^ 3

def CubicKernel (χ : Eˣ →* Multiplicative (ZMod 3)) : Prop :=
  ∀ w : Eˣ, χ w = 1 ↔ ∃ v : Eˣ, w = v ^ 3

noncomputable def charValue (χ : Eˣ →* Multiplicative (ZMod 3)) (a : E) : ZMod 3 := by
  classical
  exact if h : a = 0 then 0 else toAdd (χ (Units.mk0 a h))

#print axioms Cube
#print axioms CubicKernel
#print axioms charValue

end Andreev.Bit
