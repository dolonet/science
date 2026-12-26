import Grid.FixedGreedySelection

/-! A selected record always comes from the actual input catalogue,
including when many distinct records have the same acceptance table. -/
namespace Grid.FixedGreedy
open Finset GreedyCover
variable {G : Type} [DecidableEq G] {μ : ℕ → G} {N : ℕ}
variable {U : List ℕ} {C : List Tag} {t : Tag}

theorem process_mem (hc : C ≠ []) (fuel : List ℕ) (s : State)
    (hs : ∀ a ∈ s.2, a ∈ C) : ∀ a ∈ process C fuel s, a ∈ C := by
  induction fuel generalizing s with
  | nil =>
    intro a h; exact hs a (List.mem_reverse.mp h)
  | cons _ _ ih =>
    apply ih (update C s)
    intro a ha
    unfold update at ha
    split at ha
    · exact hs a ha
    · rcases List.mem_cons.mp ha with h|h
      · rw [h]; exact pick_member _ hc
      · exact hs _ h

theorem selected_mem (hc : C ≠ [] ∨ U = []) : ∀ a ∈ select C U, a ∈ C := by
  rcases hc with h|h
  · exact process_mem h U (U,[]) (by simp)
  · subst U; simp [select]

theorem selected_eq (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup)
    (hc : Fits C N) :
    (select C U).map (denotes μ) =
      run (C.map (denotes μ)) (imageRows μ U).card (imageRows μ U) := by
  rw [image_card hm hu hd]
  exact process_eq hm hu hd hc U []

end Grid.FixedGreedy
