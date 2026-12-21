import StampUnique
import StampOrder

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two.Affine

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

noncomputable def BitFrame.embed (e : BitFrame F m) (big : 2*s < 2^d)
    (room : d+12 ≤ m) : PackPoint s d ↪ F where
  toFun := e.address
  inj' := (e.stamp_injective (d := d) (by omega)).comp (markPoint_injective big)

theorem BitFrame.embed_apply (e : BitFrame F m) (big : 2*s < 2^d)
    (room : d+12 ≤ m) (a : PackPoint s d) :
    e.embed big room a = e.address a := rfl

theorem BitFrame.separate (e : BitFrame F m) (big : 2*s < 2^d) (room : d+12 ≤ m) :
    Separate (e.embed big room) e.alpha := by
  intro i j lt hi a b
  exact e.stamp_ne room i j lt hi (markPoint a).1 (markPoint b).1
    (markPoint a).2.1 (markPoint a).2.2 (markPoint b).2.1 (markPoint b).2.2

#print axioms BitFrame.embed_apply
#print axioms BitFrame.separate

end Andreev.Bit
