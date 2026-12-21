import TraceCost
import TraceConstruction
import SeparateOrder

namespace Andreev.Bit

open DG29.TraceControls DG285.Membership.FieldInput Andreev.Unroll

/-- Separate tables over the fields described by the input words, with no switches. -/
theorem separate_explicit (num : Numbering Bit) {I : Type} (a : I → TraceInput)
    (c : ∀ i, TraceSource (a i).s)
    (wide : ∀ i, (2 : ℕ)^40 * (a i).s ≤ 2^(a i).m)
    (low : ∀ i, 2^40 * (a i).s ≤ (a i).k)
    (high : ∀ i, 2^40 * (a i).s ≤ Q (a i).f - (a i).k) :
    letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
    letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
      binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).card)
    letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun i => ZMod.algebra _ _
    ∃ t : ∀ i, TraceTable (AdjoinRoot (a i).f) (Fin 0) (c i).n (a i).k
        (fun _ x => (c i).C.accepted x),
      DirectOrder (fun i => wordPair (a i).word (circuitWord (c i).C))
          (fun i => (a i).number) num t ∧
        DirectCost (fun i => wordPair (a i).word (circuitWord (c i).C))
          (fun i => (a i).number) num t := by
  letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
  have card : ∀ i, Fintype.card (AdjoinRoot (a i).f) = 4 ^ (a i).m := fun i =>
    (card_residue (a i).f (a i).monic).trans (a i).card
  letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i => binary_char_of_order (card i)
  letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun i => ZMod.algebra _ _
  have input := WordTime.self (fun i => wordPair (a i).word (circuitWord (c i).C))
  have ops := TraceInput.field_time.pull a input.left
  have gap : ∀ i, 2^40 * (a i).s ≤ Fintype.card (AdjoinRoot (a i).f) - (a i).k := by
    intro i
    rw [card_residue (a i).f (a i).monic]
    exact high i
  obtain ⟨t, order⟩ := separate_order ops card num input.left.left input.left.right.right.right
    input.right.left.left input.right (fun i => (c i).fit) (fun i => (a i).hs) wide low gap
  exact ⟨t, order, order.cost (fun i => (a i).with_source (c i)) (fun i => (a i).below)⟩

#print axioms Andreev.Bit.separate_explicit

end Andreev.Bit
