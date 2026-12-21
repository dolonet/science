import PinGraphTime
import PaperRoom
import OrderTime
import BuildField
import GenerateColor
import PinColors

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native Andreev.Routing DG285.Membership.FieldInput

noncomputable def BuildInput.fieldFin (i : BuildInput) : Fintype (AdjoinRoot i.f) :=
  residueFintype i.f i.monic

attribute [local instance] BuildInput.fieldFin

namespace BuildInput

noncomputable abbrev width (i : BuildInput) := Nat.log 2 (Fintype.card (AdjoinRoot i.f)) + 1

theorem widthTime : WordTime word (fun i => marks i.width) :=
  (field_time.size.order.logTwo (fun _ => Fintype.one_lt_card)).add
    (WordTime.fixed word (marks 1))

private theorem budget (i : BuildInput) :
    let N := Fintype.card (Vertices i.n i.m) + Fintype.card (Comparisons i.n i.m) + 1
    1 ≤ i.width ∧ Fintype.card (AdjoinRoot i.f) ≤ 2 ^ i.width ∧
    (6000000 * N * i.width)^2 ≤ Fintype.card (AdjoinRoot i.f) ∧
    6000000 * N * i.width ≤ i.k := by
  intro N
  have room : (4 * (12126000000 : ℕ) : ℝ) * i.s * Real.logb 2 (Fintype.card (AdjoinRoot i.f))
      ≤ min (i.k : ℝ) (Real.sqrt (Fintype.card (AdjoinRoot i.f))) := by
    have hc : Fintype.card (AdjoinRoot i.f) = Q i.f := card_residue i.f i.monic
    rw [hc]
    rw [show (4 * (12126000000 : ℕ) : ℝ) = 48504000000 by norm_num]
    exact i.room
  obtain ⟨hl, hw, hq, hk⟩ := explicit_paper_room 12126000000 i.hs Fintype.one_lt_card room
  have size := graph_size i.c
  have le : 6000000 * N * i.width ≤ 12126000000 * (i.s+1) * i.width :=
    Nat.mul_le_mul_right _ (by have := i.hm; dsimp [N]; omega)
  exact ⟨hl, hw, (Nat.pow_le_pow_left le 2).trans hq, le.trans hk⟩

/-- Original comparison graph with the full degree budget. -/
theorem placement :
    ∃ g : ∀ i : BuildInput, PlacedGraph (graph i.c) (AdjoinRoot i.f) i.k,
      PlacementTime word (fun i => vertexNum i.n i.m) (fun i => comparisonNum i.n i.m)
        number g := by
  classical
  have limits (i : BuildInput) :
      let N := Fintype.card (Vertices i.n i.m) + Fintype.card (Comparisons i.n i.m) + 1
      (1000000 * N * i.width)^2 ≤ Fintype.card (AdjoinRoot i.f) ∧
      1000000 * N * i.width ≤ i.k := by
    intro N
    have le : 1000000 * N * i.width ≤ 6000000 * N * i.width :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact ⟨(Nat.pow_le_pow_left le 2).trans (budget i).2.2.1, le.trans (budget i).2.2.2⟩
  obtain ⟨g,time,_⟩ := (graphTime.placement field_time widthTime
    (fun i => (budget i).1) (fun i => (budget i).2.1)
    (fun i => (limits i).1) (fun i => (limits i).2)).2
  exact ⟨g,time⟩

/-- Adding the palette constraints still permits one third of the degree budget. -/
theorem pinnedPlacement :
    ∃ g : ∀ i : BuildInput, PlacedGraph (Andreev.Trace.pinGraph (graph i.c))
      (AdjoinRoot i.f) (i.k / 3),
      PlacementTime word (fun i => vertexNum i.n i.m)
        (fun i => pinNum (vertexNum i.n i.m) (comparisonNum i.n i.m) (graph i.c))
        number g := by
  classical
  letI : ∀ i : BuildInput, Fintype (Andreev.Trace.Edges (graph i.c)) := fun i => inferInstance
  have limits (i : BuildInput) :
      let N := Fintype.card (Vertices i.n i.m) +
        Fintype.card (Andreev.Trace.Edges (graph i.c)) + 1
      (1000000 * N * i.width)^2 ≤ Fintype.card (AdjoinRoot i.f) ∧
      1000000 * N * i.width ≤ i.k / 3 := by
    intro N
    have hedge := Andreev.Trace.pin_edges_card_le (graph i.c)
    have le : 3 * (1000000 * N * i.width) ≤ 6000000 *
        (Fintype.card (Vertices i.n i.m) + Fintype.card (Comparisons i.n i.m) + 1) * i.width := by
      rw [← Nat.mul_assoc 3]
      exact Nat.mul_le_mul_right _ (by dsimp [N]; omega)
    have cut := le.trans (budget i).2.2.2
    exact ⟨(Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans le)
      2).trans (budget i).2.2.1, by omega⟩
  obtain ⟨g,time,_⟩ := (graphTime.pins.placement field_time widthTime
    (fun i => (budget i).1) (fun i => (budget i).2.1)
    (fun i => (limits i).1) (fun i => (limits i).2)).2
  exact ⟨g,time⟩

end BuildInput

#print axioms BuildInput.fieldFin
#print axioms BuildInput.width
#print axioms BuildInput.widthTime
#print axioms BuildInput.placement
#print axioms BuildInput.pinnedPlacement

end Andreev.Bit
