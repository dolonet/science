import InputPlacement
import LargeGraph

namespace Andreev.Bit.BuildInput

open Andreev.Network Andreev.Network.Native Andreev.Routing DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

private theorem paperBudget (i : BuildInput) :
    1 ≤ i.width ∧ Fintype.card (AdjoinRoot i.f) ≤ 2 ^ i.width ∧
    (12126000000 * (i.s + 1) * i.width)^2 ≤ Fintype.card (AdjoinRoot i.f) ∧
    12126000000 * (i.s + 1) * i.width ≤ i.k := by
  apply explicit_paper_room 12126000000 i.hs Fintype.one_lt_card
  rw [card_residue i.f i.monic]
  rw [show (4 * (12126000000 : ℕ) : ℝ) = 48504000000 by norm_num]
  exact i.room

private theorem placeWithSize {E : BuildInput → Type} [∀ i, Fintype (E i)]
    {e : ∀ i, Numbering (E i)} {k : BuildInput → ℕ}
    {H : ∀ i, Graph (Vertices i.n i.m) (E i) (Fin i.n)}
    (time : GraphTime word (fun i => vertexNum i.n i.m) e
      (fun i => Numbering.fin i.n) H)
    (edges : ∀ i, Fintype.card (E i) ≤
      Fintype.card (Comparisons i.n i.m) + Fintype.card (Vertices i.n i.m))
    (cap : ∀ i, i.k / 3 ≤ k i) :
    ∃ g : ∀ i, PlacedGraph (H i) (AdjoinRoot i.f) (k i),
      PlacementTime word (fun i => vertexNum i.n i.m) e number g ∧
      ∀ i, 1000 * Fintype.card (g i).T ≤ 12126000000 * (i.s + 1) * i.width := by
  classical
  have limits (i : BuildInput) :
      3 * (1000000 * (Fintype.card (Vertices i.n i.m) + Fintype.card (E i) + 1) *
        i.width) ≤ 12126000000 * (i.s + 1) * i.width := by
    have size := graph_size i.c
    have hm := i.hm
    have he := edges i
    rw [← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g, placed, rows⟩ := (time.placement field_time widthTime
    (fun i => (paperBudget i).1) (fun i => (paperBudget i).2.1)
    (fun i => (Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (limits i))
      2).trans (paperBudget i).2.2.1)
    (fun i => (show _ ≤ i.k / 3 by
      have := (limits i).trans (paperBudget i).2.2.2
      omega).trans (cap i))).2
  refine ⟨g, placed, fun i => ?_⟩
  have ports : Fintype.card (Port (E i)) = 3 * Fintype.card (E i) := by
    simp [Port]
    omega
  have width : 34 * i.width + 1 ≤ 35 * i.width := by
    have := (paperBudget i).1
    omega
  have edgeSize : Fintype.card (E i) ≤ 2020 * (i.s + 1) := by
    have := edges i
    have := graph_size i.c
    have := i.hm
    omega
  calc
    _ ≤ 1000 * ((3 * Fintype.card (E i)) * (2 * (34 * i.width + 1))) :=
      Nat.mul_le_mul_left _ (ports ▸ rows i)
    _ ≤ 1000 * ((3 * (2020 * (i.s + 1))) * (2 * (35 * i.width))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ edgeSize)
        (Nat.mul_le_mul_left _ width))
    _ = 424200000 * (i.s + 1) * i.width := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- The ordinary comparison graph with its full degree budget and a row bound. -/
theorem sizedPlacement :
    ∃ g : ∀ i : BuildInput, PlacedGraph (graph i.c) (AdjoinRoot i.f) i.k,
      PlacementTime word (fun i => vertexNum i.n i.m) (fun i => comparisonNum i.n i.m)
        number g ∧
      ∀ i, 1000 * Fintype.card (g i).T ≤ 12126000000 * (i.s + 1) * i.width := by
  exact placeWithSize graphTime (fun _ => Nat.le_add_right _ _)
    (fun i => Nat.div_le_self i.k 3)

/-- The pinned comparison graph with one third of the degree budget and a row bound. -/
theorem sizedPinnedPlacement :
    ∃ g : ∀ i : BuildInput, PlacedGraph (Andreev.Trace.pinGraph (graph i.c))
      (AdjoinRoot i.f) (i.k / 3),
      PlacementTime word (fun i => vertexNum i.n i.m)
        (fun i => pinNum (vertexNum i.n i.m) (comparisonNum i.n i.m) (graph i.c))
        number g ∧
      ∀ i, 1000 * Fintype.card (g i).T ≤ 12126000000 * (i.s + 1) * i.width := by
  letI : ∀ i : BuildInput, Fintype (Andreev.Trace.Edges (graph i.c)) := fun i => inferInstance
  exact placeWithSize graphTime.pins (fun i => Andreev.Trace.pin_edges_card_le (graph i.c))
    (fun _ => le_rfl)

end Andreev.Bit.BuildInput

#print axioms Andreev.Bit.BuildInput.sizedPlacement
#print axioms Andreev.Bit.BuildInput.sizedPinnedPlacement
