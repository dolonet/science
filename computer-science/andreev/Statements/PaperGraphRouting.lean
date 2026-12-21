import PaperGraphConstruction
import OrderBound

namespace Andreev.Bit.PaperGraph

open Andreev.Network Andreev.Routing

namespace Request

abbrev RoutingAlphabet := Unit ⊕ (Bool ⊕ (Bool ⊕ Bool))

/-- The parameter rank, incidence masks of the copy trees, the table of
comparison address ranks, and the mask of retained addresses. In the
orbit graph the tree edges are uniquely specified by the incidence masks. -/
noncomputable def routingOutput (i : Request) (c : AdjoinRoot i.f)
    (U : Fin i.n → Finset (Option (AdjoinRoot i.f)))
    (f : Fin i.m ↪ Option (AdjoinRoot i.f)) : List RoutingAlphabet :=
  letI : DecidableEq (AdjoinRoot i.f) := Classical.decEq _
  let z := i.number.option
  let v := (Numbering.fin i.n).prod z
  wordPair (marks (i.number.rank c).val) (wordPair
    (List.ofFn (fun j => truthBit ((v.elem j).2 ∈ U (v.elem j).1)))
    (wordPair (numericTable (fun a : Fin i.m => z.rank (f a)))
      (List.ofFn (fun j => truthBit (z.elem j ∈ kept U f)))))

/-- The single machine writes the complete placement in polynomial time
as a function of the field order under the real hypothesis of Lemma 5. -/
theorem routingOrder {I : Type*} (s : I → Request) (h : ∀ j, (s j).RoutingRoom) :
    letI : ∀ j, DecidableEq (AdjoinRoot (s j).f) := fun _ => Classical.decEq _
    ∃ (c : ∀ j, AdjoinRoot (s j).f)
      (U : ∀ j, Fin (s j).n → Finset (Option (AdjoinRoot (s j).f)))
      (f : ∀ j, Fin (s j).m ↪ Option (AdjoinRoot (s j).f)),
      OrderTime (fun j => (s j).q) (fun j => (s j).routingWord)
        (fun j => (s j).routingOutput (c j) (U j) (f j)) ∧
      ∀ j, c j ≠ 0 ∧ c j ^ 6 ≠ 1 ∧ ForestPlacement (s j).graph (c j) (34 * (s j).L + 1) (U j) (f j) := by
  letI : ∀ j, DecidableEq (AdjoinRoot (s j).f) := fun _ => Classical.decEq _
  obtain ⟨c, U, f, param, trees, edges, retained, valid⟩ := routing s h
  exact ⟨c, U, f, (WordTime.pair param (WordTime.pair trees (WordTime.pair edges retained))).orderTime 15
    (fun j => (s j).routingWord_length (h j)), valid⟩

end Request

#print axioms Request.routingOutput
#print axioms Request.routingOrder

end Andreev.Bit.PaperGraph
