import PlacedGraph
import Fractions

namespace Andreev.Trace

open Andreev.Network

variable {V E I Y : Type} [AddCommGroup Y]

abbrev Extra (H : Graph V E I) := {v : V // H.src H.anchor ≠ v}
abbrev Edges (H : Graph V E I) := E ⊕ Extra H

/-- One additional edge from the first pin for every other vertex. -/
def pinGraph (H : Graph V E I) : Graph V (Edges H) I where
  src := Sum.elim H.src (fun _ => H.src H.anchor)
  dst := Sum.elim H.dst (fun j => j.val)
  anchor := .inl H.anchor
  tests := Sum.elim H.tests (fun _ _ => True)
  data := ⟨fun i => .inl (H.data i), fun _ _ h => H.data.injective (Sum.inl.inj h)⟩
  loopless := by
    rintro (e|j)
    · exact H.loopless e
    · exact j.property
  connected := by
    intro v
    by_cases h : H.src H.anchor = v
    · subst v
      exact .refl
    · exact Relation.ReflTransGen.single ⟨.inr ⟨v,h⟩, Or.inl ⟨rfl,rfl⟩⟩
  away := fun i h => H.away i (Sum.inl.inj h)
  free := H.free

def pinTest (H : Graph V E I) (enc : ZMod 3 ↪ Y) [DecidableEq Y] :
    Edges H → Y → Prop
  | .inl e, d => H.tests e (decide (d ≠ 0)) ∧ (e = H.anchor → d = enc 1 - enc 0)
  | .inr _, d => ∃ a, d = enc a - enc 0

def VecPass {A : Type} (H : Graph V E I) (test : E → A → Prop) [AddCommGroup A]
    (f : V → A) : Prop :=
  f (H.src H.anchor) = 0 ∧ ∀ e, test e (f (H.dst e) - f (H.src e))

variable {T J L : Type}

open Andreev.Comparison

def rowTest [DecidableEq V] {H : Graph V E I} {l : T → L} {r : T → J}
    (M : CopyMap H (tail l J) (head L r)) (test : E → Y → Prop) (t : T) (y : Y) : Prop :=
  (t ∉ Set.range M.place → y = 0) ∧
  ∀ e, M.place e = t →
    test e (if M.owner (tail l J t) = H.src e then y else -y)

end Andreev.Trace
