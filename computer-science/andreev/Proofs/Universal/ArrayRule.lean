import CanonicalArray
import PanelShift
import RunRecords

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ} (e : BitFrame F m)
  (big : 2*s < 2^d) (room : 32 * packSlots d + 5 ≤ m)

/-- A site tests only its two field readings. -/
def ArrayRule : PackPoint s d → F → F → Prop
  | .inl _, v, w => (v = 0 ∨ v = 1) ∧ w = 0
  | .inr (.inl a), v, w => e.recordField (e.unpackRecord room v) = v ∧
      SiteRule big a (e.unpackRecord room v) (e.panelRead room w)
  | .inr (.inr _), v, _ => v = 0

def ArrayOK (f : PackPoint s d → F) (u : PanelCoord d → Bit) : Prop :=
  e.Canonical room f ∧ ∀ a, SiteRule big a (e.blockRecords room f a) (toPanel u a)

theorem array_local (f w : PackPoint s d → F) (hw : ∀ i, w (.inl i) = 0) :
    (∀ i, e.ArrayRule big room i (f i) (w i)) ↔ e.ArrayOK big room f (e.panelBits room w) := by
  constructor
  · intro h
    exact ⟨⟨fun i => (h (.inl i)).1, fun a => (h (.inr (.inl a))).1,
      fun i => h (.inr (.inr i))⟩, fun a => (h (.inr (.inl a))).2⟩
  · rintro ⟨⟨input,block,check⟩,pass⟩ (i | a | i)
    · exact ⟨input i,hw i⟩
    · exact ⟨block a,pass a⟩
    · exact check i

theorem data_rule (i : Fin s) (v w : F) :
    e.ArrayRule big room (.inl i) v w ↔ (v = 0 ∨ v = 1) ∧ w = 0 := Iff.rfl

end BitFrame

#print axioms BitFrame.array_local
#print axioms BitFrame.data_rule

end Andreev.Bit
