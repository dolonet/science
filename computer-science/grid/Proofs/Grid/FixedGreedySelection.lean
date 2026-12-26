import Grid.FixedGreedySets

/-! The retained records have exactly the sequence of sets used in
the harmonic-number proof, with the same tie rule. -/
namespace Grid.FixedGreedy
open Finset GreedyCover
variable {G : Type} [DecidableEq G] {μ : ℕ → G} {N : ℕ}
variable {U : List ℕ} {C : List Tag} {t : Tag}

theorem pick_inside (U : List ℕ) (hc : Fits C N) : Inside (pick U C).2 N := by
  rcases pick_mem U C with h|h
  · exact hc _ h
  · rw [h]; intro _ he; contradiction

theorem pick_member (U : List ℕ) (hc : C ≠ []) : pick U C ∈ C := by
  induction C with
  | nil => contradiction
  | cons a t ih =>
    change prefer U a (pick U t) ∈ a :: t
    unfold prefer
    split
    · exact List.mem_cons_self ..
    · next h =>
        refine List.mem_cons_of_mem _ (ih ?_)
        intro he; subst t
        have h0 : gain U (pick U []) = 0 := by
          change (U.filter (fun _ => false)).length = 0
          simp
        exact h (decide_eq_true (h0.trans_le (Nat.zero_le _)))

theorem pick_eq (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup) (hc : Fits C N) :
    denotes μ (pick U C) = best (imageRows μ U) (C.map (denotes μ)) := by
  induction C with
  | nil => simp [pick,best,denotes,imageRows]
  | cons a t ih =>
    have ht : Fits t N := fun s hs => hc _ (List.mem_cons_of_mem _ hs)
    have ha := hc a (List.mem_cons_self ..)
    change denotes μ (prefer U a (pick U t)) = _
    rw [List.map_cons,best,prefer,gain_eq hm hu hd (pick_inside U ht),gain_eq hm hu hd ha,ih ht]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · exact ih ht

def tailRows (U : List ℕ) (C : List Tag) := U.filter (fun i => !(covered (pick U C) i))

theorem step (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup) (hc : Fits C N) :
    imageRows μ (tailRows U C) = imageRows μ U \ best (imageRows μ U) (C.map (denotes μ)) := by
  rw [tailRows,subtract hm hu (pick_inside U hc),pick_eq hm hu hd hc]

def process (C : List Tag) (fuel : List ℕ) (s : State) :=
  (fuel.foldl (fun u _ => update C u) s).2.reverse

theorem process_nil (C : List Tag) (fuel : List ℕ) (s : List Tag) :
    process C fuel ([],s) = s.reverse := by
  induction fuel with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem process_eq (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup)
    (hc : Fits C N) (fuel : List ℕ) (s : List Tag) :
    (process C fuel (U,s)).map (denotes μ) =
      s.reverse.map (denotes μ) ++ run (C.map (denotes μ)) fuel.length (imageRows μ U) := by
  induction fuel generalizing U s with
  | nil => simp [process,run]
  | cons a f ih =>
    by_cases h : U.length = 0
    · have he := List.length_eq_zero.mp h
      subst U
      rw [process_nil]
      simp [run,imageRows]
    have hn : imageRows μ U ≠ ∅ := by
      intro he
      apply h
      rw [← image_card hm hu hd,he,card_empty]
    have up : update C (U,s) = (tailRows U C,pick U C::s) := by
      simp only [update,decide_eq_true_eq,if_neg h]; rfl
    change (process C f (update C (U,s))).map _ = _
    rw [up,ih (U:=tailRows U C) (inside_filter hu _) (hd.filter _),List.reverse_cons,List.map_append,
      List.append_assoc,List.map_singleton,List.singleton_append,List.length_cons,run,if_neg hn,
      step hm hu hd hc,pick_eq hm hu hd hc]

end Grid.FixedGreedy
