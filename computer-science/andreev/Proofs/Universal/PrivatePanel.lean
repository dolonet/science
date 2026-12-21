import CompactArray

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

namespace BitFrame

variable (e : BitFrame F m)

noncomputable def lowBit (hm : 0 < m) : F →ₗ[Bit] Bit :=
  (LinearMap.proj (⟨0, hm⟩ : Fin m)).comp e.coord.toLinearMap

theorem low_one (hm : 0 < m) : e.lowBit hm 1 = 1 := by
  let j : Fin m := ⟨0, hm⟩
  change e.coord 1 j = 1
  simpa only [j, pow_zero, if_true] using e.power j j

theorem low_scalar (hm : 0 < m) (b : Bool) :
    e.lowBit hm (if b then 1 else 0) = scalarBit b := by
  cases b
  · exact map_zero _
  · exact e.low_one _

/-- At a program position the local constraint is a single linear bit.
A separate translated check restricts the whole private value to a bit. -/
def PrivateRule (hm : 0 < m) (pin : Prop) (b : Bit) (v w : F) : Prop :=
  (pin → e.lowBit hm v = b) ∧ (¬ pin → (v = 0 ∨ v = 1) ∧ w = 0)

def DirectRule (big : 2*s < 2^d) (room : 22 * packSlots d + 5 ≤ m)
    (u : Compact.Tap s d → Bit) (pin : Fin s → Prop) (b : Fin s → Bit) :
    PackPoint s d → F → F → Prop
  | .inl j, v, w => e.PrivateRule (by omega) (pin j) (b j) v w
  | .inr (.inl a), v, w => e.recordField (Compact.unpackRecord e room v) = v ∧
      SiteRule big a (Compact.unpackRecord e room v)
        (Compact.controls (Compact.probes e room s w + u) a)
  | .inr (.inr _), v, w => v = 0 ∧ (w = 0 ∨ w = 1)

end BitFrame

def MatchesPins (pin : Fin s → Prop) (b : Fin s → Bit) (x : Fin s → Bool) : Prop :=
  ∀ j, pin j → scalarBit (x j) = b j

#print axioms BitFrame.low_one
#print axioms BitFrame.low_scalar
#print axioms BitFrame.DirectRule
#print axioms MatchesPins

end Andreev.Bit
