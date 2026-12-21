import InputPlacement

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

theorem PlacementTime.tests (h : PlacementTime x v e z p) (g : GraphTime x v e d H)
    (b : Bool) : TestTime x (fun i => (p i).t) (fun i a => (p i).copy.test a b) := by
  refine TestTime.build _ h.size ?_
  intro J B _ y s a env ha
  have edges := g.edges.pull s env
  have placed := h.place.pull s env
  have positionSize := h.size.pull s env
  have sourceTest := (g.tests b).pull s env
  -- For false, scan for a rejecting comparison. For true, scan for an accepting one.
  have edgeTest : TestTime y (fun j => e (s j))
      (fun j edge => (p (s j)).copy.place edge = a j ∧
        ((H (s j)).tests edge b ↔ b = true)) := by
    refine TestTime.build _ edges ?_
    intro L C _ w r edge input hedge
    have place := (placed.pull r input).apply (positionSize.pull r input) hedge
    have atPosition := place.eq (ha.pull r input)
    have allowed := (sourceTest.pull r input).apply hedge
    cases b
    · simpa only [Bool.false_eq_true, iff_false] using atPosition.truthAnd allowed.truthNot
    · simpa only [iff_true] using atPosition.truthAnd allowed
  have scan := edgeTest.any edges
  cases b
  · refine scan.truthNot.congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun q : Prop => [truthBit q])
    apply propext
    simp only [CopyMap.test, Bool.false_eq_true, iff_false, not_exists,
      not_and, not_not, implies_true, and_true]
  · refine scan.congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun q : Prop => [truthBit q])
    apply propext
    simp only [iff_true]
    constructor
    · rintro ⟨edge, he, allowed⟩
      refine ⟨fun edge' he' => ?_, fun missing => (missing ⟨edge, he⟩).elim⟩
      have eq := (p (s j)).copy.place.injective (he'.trans he.symm)
      simpa only [eq] using allowed
    · rintro ⟨allowed, requiresFalse⟩
      have present : a j ∈ Set.range (p (s j)).copy.place := by
        by_contra missing
        cases requiresFalse missing
      obtain ⟨edge, he⟩ := present
      exact ⟨edge, he, allowed edge he⟩

theorem PlacementTime.data (h : PlacementTime x v e z p) (g : GraphTime x v e d H) :
    MapTime x d (fun i => (p i).t) (fun i j => (p i).copy.place ((H i).data j)) :=
  h.place.comp g.data g.inputs g.edges h.size

theorem PlacementTime.anchor (h : PlacementTime x v e z p) (g : GraphTime x v e d H) :
    ValueTime x (fun i => (p i).t) (fun i => (p i).copy.place (H i).anchor) :=
  h.place.apply h.size g.anchor

#print axioms PlacementTime.tests
#print axioms PlacementTime.data
#print axioms PlacementTime.anchor

end Andreev.Bit
