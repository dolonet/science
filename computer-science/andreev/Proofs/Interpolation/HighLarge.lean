import HighPlacement
import SignTable
import LargeGraph

namespace Andreev.Network

open Andreev.Bit Andreev.Bit.WideInput Native Andreev.Comparison DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin BuildInput.squareFin
  BuildInput.squareIrred BuildInput.squareChar

/-- Compute all rows from the placement in characteristic at least five. -/
theorem high_large {I : Type*} (s : I → WideInput)
    (hp : ∀ i, 5 ≤ (s i).a.p) (bound : ∀ i,
      (194016000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
        highMargin (Q (s i).a.f) (s i).cap) : Built s := by
  classical
  have facts (i : I) : (2 : AdjoinRoot (s i).a.f) ≠ 0 ∧
      Fintype.card (AdjoinRoot (s i).a.f) % 3 ≠ 0 := by
    letI : CharP (AdjoinRoot (s i).a.f) (s i).a.p :=
      charP_of_injective_algebraMap' (ZMod (s i).a.p) _ _
    exact field_orbit_lists_char_ge_five _ _ (hp i)
  let x (i : I) := (s i).word
  let split (i : I) := Fintype.card (AdjoinRoot (s i).a.f) % 3 = 1
  have env : WordTime x (fun i => (s i).a.word) := (WordTime.self x).left
  have fld := BuildInput.field_time.pull (fun i => (s i).a) env
  have test : WordTime x (fun i => [truthBit (split i)]) :=
    WordTime.ofDecide ((fld.size.order.mod (WordTime.fixed x (marks 3))).equal
      (WordTime.fixed x (marks 1)))
  obtain ⟨p, time, size⟩ := BuildInput.sizedPlacement
  have cap : WordTime x (fun i => marks (s i).cap) := (WordTime.self x).right
  have limits (i : I) := high_placement (s i) (bound i) (size (s i).a)
  have ord (i : I) : Andreev.Signs.SignOrder (s i).a.number :=
    Andreev.Signs.residue_signs (s i).a.f (s i).a.monic (facts i).1
  unfold Built
  refine GraphTableTime.cases test ?_ ?_
  · let r : {i // split i} → BuildInput := fun j => (s j.val).a
    have input := env.reindex (fun j : {i // split i} => j.val)
    exact ((time.pull r input).raiseCap (fun j => (s j.val).inc)).signSplit
      (BuildInput.graphTime.pull r input) (BuildInput.field_time.pull r input)
      (cap.reindex (fun j : {i // split i} => j.val))
      (fun j => ord j.val) (fun j => (limits j.val).1) (fun j => (limits j.val).2)
      (fun j => (facts j.val).1)
      (fun j => j.property)
  · let r : {i // ¬split i} → BuildInput := fun j => (s j.val).a
    have input := env.reindex (fun j : {i // ¬split i} => j.val)
    obtain ⟨large, ι, embed⟩ := BuildInput.squareExtension
    refine ((time.pull r input).raiseCap (fun j => (s j.val).inc)).signPaired
      (BuildInput.graphTime.pull r input) (BuildInput.field_time.pull r input)
      (cap.reindex (fun j : {i // ¬split i} => j.val))
      (fun j => ord j.val) (fun j => (limits j.val).1) (fun j => (limits j.val).2)
      (fun j => (facts j.val).1) ?_
      (large.pull r input) (embed.pull r input) ?_
    · intro j
      have ne := (facts j.val).2
      have rem := j.property
      dsimp only [split, r] at *
      omega
    · intro j
      rw [BuildInput.squareOrder, card_residue (r j).f (r j).monic]

end Andreev.Network

#print axioms Andreev.Network.high_large
