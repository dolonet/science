import Grid.ShortestCountPaths
import Mathlib.Order.WellFoundedSet

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {D T : Finset G} {H : Finset (G × G)}

def Edge (H : Finset (G × G)) (u v : G) : Prop := (u, v) ∈ H

/-- Acyclicity for a loopless finite directed graph, written as absence of a closed walk. -/
def Acyclic (H : Finset (G × G)) : Prop :=
  ∀ u, ¬ Relation.TransGen (Edge H) u u

private theorem walk_vertices (hH : H ⊆ T ×ˢ T) {u v : G}
    (walk : Relation.TransGen (Edge H) u v) :
    ∃ S ⊆ T, u ∈ S ∧ ∀ x ∈ S, ∃ y ∈ insert v S, Edge H x y := by
  induction walk with
  | single h =>
    refine ⟨{u}, singleton_subset_iff.mpr (mem_product.mp (hH h)).1,
      mem_singleton_self _, ?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨_, mem_insert_self _ _, h⟩
  | @tail b c _ h ih =>
    obtain ⟨S, hS, hu, out⟩ := ih
    refine ⟨insert b S, insert_subset (mem_product.mp (hH h)).1 hS,
      mem_insert_of_mem hu, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hxS
    · exact ⟨c, mem_insert_self _ _, h⟩
    · obtain ⟨y, hy, he⟩ := out x hxS
      exact ⟨y, mem_insert_of_mem hy, he⟩

theorem hasSinks_iff_acyclic (hH : H ⊆ T ×ˢ T) :
    HasSinks T H ↔ Acyclic H := by
  constructor
  · intro hs u loop
    obtain ⟨S, hS, hu, edges⟩ := walk_vertices hH loop
    obtain ⟨x, hx, hout⟩ := hs S hS ⟨u, hu⟩
    obtain ⟨y, hy, he⟩ := edges x hx
    exact hout y (by simpa only [insert_eq_of_mem hu] using hy) he
  · intro ac S _ hn
    let r : G → G → Prop := fun u v => Relation.TransGen (Edge H) v u
    letI : IsStrictOrder G r :=
      { irrefl := ac, trans := fun _ _ _ a b => b.trans a }
    have wf : WellFounded (fun a b : (↑S : Set G) => r a b) := S.finite_toSet.wellFoundedOn
    obtain ⟨u, _, hu⟩ := wf.has_min Set.univ (by
      obtain ⟨x, hx⟩ := hn
      exact ⟨⟨x, hx⟩, Set.mem_univ _⟩)
    exact ⟨u.1, u.2, fun v hv h => hu ⟨v, hv⟩ (Set.mem_univ _) (Relation.TransGen.single h)⟩

theorem allowed_in_product : allowedArcs D T ⊆ T ×ˢ T := filter_subset _ _

/-- All labelled acyclic digraphs with their vertices in T and exactly j arcs. -/
noncomputable def acyclicDigraphs (T : Finset G) (j : ℕ) : Finset (Finset (G × G)) := by
  classical
  exact ((T ×ˢ T).powersetCard j).filter Acyclic

theorem mem_acyclicDigraphs {j : ℕ} :
    H ∈ acyclicDigraphs T j ↔ H ⊆ T ×ˢ T ∧ H.card = j ∧ Acyclic H := by
  classical
  simp [acyclicDigraphs, and_assoc]

theorem singleton_acyclic (hD : D.card = 1) :
    H ⊆ allowedArcs D T ∧ HasSinks T H ↔ H ⊆ T ×ˢ T ∧ Acyclic H := by
  constructor
  · rintro ⟨hH, hs⟩
    have hprod := hH.trans allowed_in_product
    exact ⟨hprod, (hasSinks_iff_acyclic hprod).mp hs⟩
  · rintro ⟨hH, ac⟩
    refine ⟨?_, (hasSinks_iff_acyclic hH).mpr ac⟩
    intro p hp
    obtain ⟨u, v⟩ := p
    have hu := mem_product.mp (hH hp)
    refine (singleton_arcs hD).mpr ⟨hu.1, hu.2, ?_⟩
    intro he
    subst v
    exact ac u (.single hp)

end Grid.Isolation.Shortest
