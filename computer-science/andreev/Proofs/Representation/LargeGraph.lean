import GraphCases
import TwoPlacements
import BuildSquare

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native Andreev.Comparison DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin BuildInput.squareFin
  BuildInput.squareIrred BuildInput.squareChar

namespace BuildInput

theorem upper_card (i : BuildInput) : i.k ≤ Fintype.card (AdjoinRoot i.f) / 3 := by
  rw [card_residue i.f i.monic]
  exact i.upper

theorem capTime : WordTime word (fun i => marks i.k) :=
  (WordTime.self word).right.right.right.right

abbrev GraphRep (i : BuildInput) := GraphTable (graph i.c) (AdjoinRoot i.f) i.k

def ConstructGraph {I : Type*} (s : I → BuildInput) : Prop :=
  ∃ r : ∀ i, (s i).GraphRep,
    GraphTableTime (fun i => (s i).word) (fun i => vertexNum (s i).n (s i).m)
      (fun i => Numbering.fin (s i).n) (fun i => (s i).number) r

theorem largeGraph {I : Type*} (s : I → BuildInput) (hp : ∀ i, 5 ≤ (s i).p) :
    ConstructGraph s := by
  classical
  have facts (i : I) : (2 : AdjoinRoot (s i).f) ≠ 0 ∧
      Fintype.card (AdjoinRoot (s i).f) % 3 ≠ 0 := by
    letI : CharP (AdjoinRoot (s i).f) (s i).p :=
      charP_of_injective_algebraMap' (ZMod (s i).p) _ _
    exact field_orbit_lists_char_ge_five _ _ (hp i)
  let x (i : I) := (s i).word
  let split (i : I) := Fintype.card (AdjoinRoot (s i).f) % 3 = 1
  have env := WordTime.self x
  have fld := field_time.pull s env
  have test : WordTime x (fun i => [truthBit (split i)]) :=
    WordTime.ofDecide ((fld.size.order.mod (WordTime.fixed x (marks 3))).equal
      (WordTime.fixed x (marks 1)))
  obtain ⟨p, time⟩ := placement
  unfold ConstructGraph
  refine GraphTableTime.cases test ?_ ?_
  · let r : {i // split i} → BuildInput := fun j => s j.val
    have input := WordTime.self (fun j => (r j).word)
    exact (time.pull r input).splitTable (graphTime.pull r input) (field_time.pull r input)
      (capTime.reindex r) (fun j => (r j).upper_card) (fun j => (facts j.val).1)
      (fun j => j.property)
  · let r : {i // ¬split i} → BuildInput := fun j => s j.val
    have input := WordTime.self (fun j => (r j).word)
    obtain ⟨large, ι, embed⟩ := squareExtension
    refine (time.pull r input).pairedTable (graphTime.pull r input) (field_time.pull r input)
      (capTime.reindex r) (fun j => (r j).upper_card) (fun j => (facts j.val).1) ?_
      (large.pull r input) (embed.pull r input) ?_
    · intro j
      have ne := (facts j.val).2
      have rem := j.property
      dsimp only [split, r] at *
      omega
    · intro j
      rw [squareOrder, card_residue (r j).f (r j).monic]

#print axioms Andreev.Bit.BuildInput.upper_card
#print axioms Andreev.Bit.BuildInput.capTime
#print axioms Andreev.Bit.BuildInput.ConstructGraph
#print axioms Andreev.Bit.BuildInput.largeGraph

end BuildInput

end Andreev.Bit
