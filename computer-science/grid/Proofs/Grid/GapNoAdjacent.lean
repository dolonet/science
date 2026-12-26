import Grid.GapPairs

/-! No placement class with adjacent starts contributes a white-only
invariant search on three consecutive cells. -/
namespace Grid.White.Examples
open Finset
open SharpLine (anchor)

private instance searchTest (B T E : Finset ℤ) : Decidable (Search ∅ B T E) := by
  unfold Search Matches
  infer_instance

private theorem adjacent_obstruction :
    ∀ B ∈ subsets a,
      (Search ∅ B a a ∧ ¬ Search ∅ B a (shift a 1)) ∨
      (Search ∅ B a (shift a 1) ∧ ¬ Search ∅ B a a) ∨
      ¬ Disjoint (shift B 0) (shift B 1) := by decide

theorem no_adjacent (ht : a ∈ shapes anchor row) : (gap row a).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_of_forall_not_mem
  intro f hf
  obtain ⟨B,h,hi,_⟩ := (mem_gap ht).mp hf
  have ht' : B ∈ subsets a := by
    rw [← counts.1,mem_subsets]
    exact ⟨by simpa using h.mask,(dual_fits h.active).mpr (fun v hv => h.white hv)⟩
  rcases adjacent_obstruction B ht' with ⟨hy,hn⟩ | ⟨hy,hn⟩ | hn
  · exact hn (mem_table.mp (hi a (mem_table.mpr ⟨by decide,hy⟩) 1 (by decide))).2
  · have hs : shift (shift a 1) (-1) = a := by decide
    have H := hi (shift a 1) (mem_table.mpr ⟨by decide,hy⟩) (-1) (by decide)
    rw [hs] at H
    exact hn (mem_table.mp H).2
  · exact hn ((lemma6 h hi).1 0 (by decide) 1 (by decide) (by decide))

end Grid.White.Examples
