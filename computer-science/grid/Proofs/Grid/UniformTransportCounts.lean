import Grid.UniformTransportClasses

/-! Exact cardinalities for the two sampling denominators and both
numerators. These identities apply before any limiting operation. -/
namespace Grid.UniformTransport
open Finset Estimates
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

noncomputable def selection (X : Finset G) (many : Bool) :=
  if many then multipleSample X else sample X

theorem selection_subset (X : Finset G) (many : Bool) : selection X many ⊆ searches X := by
  classical
  cases many
  · exact fun f hf => mem_searches.mpr (mem_sample.mp hf).1
  · exact fun _ h => (mem_filter.mp h).1

namespace Embedding
variable (e : Embedding G H)

theorem selection_push (b : H) (X : Finset G) (many : Bool) (f : Finset (Finset G)) :
    e.tables b f ∈ selection (e.push b X) many ↔ f ∈ selection X many := by
  cases many
  · simp only [selection,Bool.false_eq_true,if_false,mem_sample,e.push_search,e.push_movable]
  · simp only [selection,if_true,mem_multiple,e.push_several]

theorem search_count (b : H) (X : Finset G) :
    (searches (e.push b X)).card = (searches X).card := by
  rw [← e.search_image,families,card_map]

theorem good_count (b : H) (X : Finset G) :
    (good (e.push b X)).card = (good X).card := by
  refine e.family_card b X (fun _ hf => mem_searches.mpr (mem_good.mp hf).1) ?_
    (fun _ hf => mem_searches.mpr (mem_good.mp hf).1)
  intro f hf
  simp only [mem_good,e.push_search,e.push_dictionary b (mem_searches.mp hf)]

theorem samples (b : H) (X : Finset G) (many : Bool) :
    (selection (e.push b X) many).card = (selection X many).card ∧
    (selection (e.push b X) many ∩ good (e.push b X)).card =
      (selection X many ∩ good X).card ∧
    (White.stablePart (e.push b X) (selection (e.push b X) many)).card =
      (White.stablePart X (selection X many)).card := by
  classical
  have hB := selection_subset (e.push b X) many
  have hX := selection_subset X many
  refine ⟨e.family_card b X hB (fun f _ => e.selection_push b X many f) hX,?_,?_⟩
  · apply e.family_card b X ((inter_subset_left ..).trans hB) _ ((inter_subset_left ..).trans hX)
    intro f hf
    simp only [mem_inter,e.selection_push,mem_good,e.push_search,
      e.push_dictionary b (mem_searches.mp hf)]
  · apply e.family_card b X (fun f hf => hB (mem_filter.mp hf).1) _
      (fun f hf => hX (mem_filter.mp hf).1)
    intro f _
    simp only [White.stablePart,mem_filter,e.selection_push,e.push_closed]

end Embedding
end Grid.UniformTransport
