import TraceCost
import TraceConstruction
import SeparateOrder

namespace Andreev.Bit

open DG29.TraceControls DG285.Membership.FieldInput Andreev.Unroll

/-- Uniform construction, programming and readout on explicit field words. -/
theorem trace_explicit :
    ∃ C B : ℕ, 0 < C ∧ ∀ (num : Numbering Bit) {I : Type} (a : I → TraceInput),
      (∀ i, (C : ℝ) * (a i).s ≤ min ((a i).k : ℝ) (Real.sqrt (Q (a i).f))) →
      (∀ i, (C : ℝ) * (a i).s * Real.logb 2 (a i).s ≤ (Q (a i).f : ℝ) - (a i).k) →
      letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
      letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
        binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).card)
      letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun i => ZMod.algebra _ _
      ∃ r : ∀ i, TraceSolution (AdjoinRoot (a i).f) (a i).s (a i).k,
        TraceOrder (fun i => (a i).word) (fun i => (a i).number) num r ∧
        TraceCost (fun i => (a i).word) (fun i => (a i).number) num r ∧
        ∀ i, (r i).Small B ∧
          ((a i).s : ℝ) * Real.logb 2 (a i).s ≤ (r i).index.size ∧
          ((r i).index.size : ℝ) ≤ 20480 * (a i).s * Real.logb 2 (a i).s := by
  obtain ⟨C, B, positive, construction⟩ := trace_construction.{0}
  refine ⟨C, B, positive, ?_⟩
  intro num I a wide gap
  letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
  letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
    binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).card)
  letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun i => ZMod.algebra _ _
  have fieldCard (i : I) : Fintype.card (AdjoinRoot (a i).f) = Q (a i).f :=
    card_residue (a i).f (a i).monic
  have self := WordTime.self (fun i => (a i).word)
  obtain ⟨r, order, bounds⟩ := construction (TraceInput.field_time.pull a self)
    (fun i => (fieldCard i).trans (a i).card) num self.left self.right.right.right
    (fun i => (a i).hs) (fun i => by rw [fieldCard i]; exact wide i)
    (fun i => by rw [fieldCard i]; exact gap i)
  refine ⟨r, order, order.cost ?_ (fun i => (a i).below) (fun i => (a i).hs)
    (fun i => (a i).size), bounds⟩
  intro i
  exact ((a i).word_length).trans (Nat.mul_le_mul_right _ (by decide))

#print axioms Andreev.Bit.trace_explicit

end Andreev.Bit
