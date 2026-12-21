import GraphTable
import PinGraphTime

namespace Andreev.Bit

open Andreev.Network

abbrev Watch (V E : Type) := E ⊕ (V ⊕ V)

variable {V E D : Type} [DecidableEq V]

/-- At each pin itself compare with the other pin, to avoid a loop. -/
def watchGraph (H : Graph V E D) : Graph V (Fin 1 ⊕ Watch V E) (Watch V E) where
  src := Sum.elim (fun _ => H.src H.anchor) (Sum.elim H.src
    (Sum.elim (fun _ => H.src H.anchor) (fun _ => H.dst H.anchor)))
  dst := Sum.elim (fun _ => H.dst H.anchor) (Sum.elim H.dst (Sum.elim
    (fun v => if v = H.src H.anchor then H.dst H.anchor else v)
    (fun v => if v = H.dst H.anchor then H.src H.anchor else v)))
  anchor := .inl 0
  tests := fun _ _ => True
  data := ⟨Sum.inr, Sum.inr_injective⟩
  loopless := by
    rintro (_|e|v|v)
    · exact H.loopless _
    · exact H.loopless _
    · simp only [Sum.elim_inr, Sum.elim_inl]
      split
      · exact H.loopless _
      · exact Ne.symm ‹_›
    · simp only [Sum.elim_inr, Sum.elim_inl]
      split
      · exact (H.loopless _).symm
      · exact Ne.symm ‹_›
  connected := by
    intro v
    change Relation.ReflTransGen _ (H.src H.anchor) v
    by_cases h : v = H.src H.anchor
    · rw [h]
    · exact .single ⟨.inr (.inr (.inl v)), Or.inl ⟨rfl, if_neg h⟩⟩
  away := fun _ h => by cases h
  free := fun _ _ => trivial

noncomputable def watchNum (v : Numbering V) (e : Numbering E) : Numbering (Watch V E) :=
  e.sum (v.sum v)

#print axioms watchGraph
#print axioms watchNum

end Andreev.Bit
