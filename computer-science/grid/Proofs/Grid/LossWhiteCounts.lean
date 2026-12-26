import Grid.LossWindowRelative

/-! The pure-white count in Section 5, in the sample of actual searches. -/

namespace Grid
open Finset White

section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}
variable {f : Finset (Finset G)}

/-- The invariant searches that accept the empty image. -/
noncomputable def whiteSearches (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact (searches X).filter fun f => ∅ ∈ f ∧ Closed X f

theorem mem_whiteSearches :
    f ∈ whiteSearches X ↔ IsSearch X f ∧ ∅ ∈ f ∧ Closed X f := by
  classical
  rw [whiteSearches,mem_filter,mem_searches]

/-- Every invariant search is either a dictionary search or an invariant
search accepting the empty image. -/
theorem invariant_search_count (X : Finset G) :
    (stablePart X (searches X)).card = (good X).card + (whiteSearches X).card := by
  classical
  have he : stablePart X (searches X) = good X ∪ whiteSearches X := by
    ext f
    rw [stablePart,mem_filter,mem_searches,mem_union,mem_good,mem_whiteSearches]
    constructor
    · rintro ⟨hs,hc⟩
      by_cases h : ∅ ∈ f
      · exact Or.inr ⟨hs,h,hc⟩
      · obtain ⟨A,B,T,hv,rfl⟩ := hs
        exact Or.inl ⟨⟨A,B,T,hv,rfl⟩,dictionary_table.mpr ⟨h,hc⟩⟩
    · rintro (⟨hs,hd⟩|⟨hs,_,hc⟩)
      · obtain ⟨A,B,T,hv,rfl⟩ := hs
        exact ⟨⟨A,B,T,hv,rfl⟩,(dictionary_table.mp hd).2⟩
      · exact ⟨hs,hc⟩
  have hd : Disjoint (good X) (whiteSearches X) := by
    apply disjoint_left.mpr
    intro f hg hw
    obtain ⟨⟨A,B,T,_,rfl⟩,hd⟩ := mem_good.mp hg
    exact (dictionary_table.mp hd).1 (mem_whiteSearches.mp hw).2.1
  rw [he,card_union_of_disjoint hd]

end

section
variable {G : Type} [LinearOrderedAddCommGroup G] {X : Finset G}

theorem whiteSearches_start_count (X : Finset G) (o : Anchor G) :
    (whiteSearches X).card = ∑ T ∈ shapes o X, (White.gap X T).card := by
  classical
  have he : whiteSearches X = (shapes o X).biUnion (White.gap X) := by
    ext f
    rw [whiteSearches,mem_filter,start_union o,mem_biUnion,mem_biUnion]
    exact ⟨fun ⟨⟨T,ht,hf⟩,h⟩ => ⟨T,ht,mem_filter.mpr ⟨hf,h⟩⟩,
      fun ⟨T,ht,hf⟩ => ⟨⟨T,ht,(mem_filter.mp hf).1⟩,(mem_filter.mp hf).2⟩⟩
  rw [he]
  apply card_biUnion
  intro T ht S hs hne
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (start_disjoint ht hs hne)

theorem whiteSearches_upper (X : Finset G) (o : Anchor G) :
    (whiteSearches X).card ≤ 2^X.card-1 := by
  rw [whiteSearches_start_count X o]
  calc
    _ ≤ ∑ _T ∈ shapes o X,1 := sum_le_sum (fun _ ht => White.gap_le_one ht)
    _ = (shapes o X).card := by simp
    _ ≤ _ := by rw [← card_subsets]; exact card_image_le

private theorem fixed_subsets_fits (o : Anchor G) (hn : 1 < X.card) {A : Finset G}
    (hA : A ∈ X.powerset \ badBlack X) : A.Nonempty ∧ fits X A = {0} := by
  obtain ⟨hs,hbad⟩ := mem_sdiff.mp hA
  have hsub := mem_powerset.mp hs
  have hne : A.Nonempty := by
    by_contra he
    obtain ⟨z,hz,_⟩ := boundary_attaining o hn
    rw [not_nonempty_iff_eq_empty.mp he] at hbad
    exact hbad (mem_badBlack.mpr ⟨z,hz,empty_subset _⟩)
  refine ⟨hne,Subset.antisymm ?_ (singleton_subset_iff.mpr ((fits_iff hne).mpr (by simpa using hsub)))⟩
  intro z hz
  have ht := shift_subset_iff.mp ((fits_iff hne).mp hz)
  have he := subset_inter hsub ht
  by_contra hh
  have hne' : -z ≠ 0 := neg_ne_zero.mpr (by simpa using hh)
  exact hbad (mem_badBlack.mpr ⟨-z,mem_deltas.mpr ⟨hne',hne.mono he⟩,he⟩)

/-- Each nonempty subset that cannot move contributes a different invariant
white search, by its start-shape class. -/
theorem whiteSearches_lower (X : Finset G) (o : Anchor G) (hn : 1 < X.card) :
    (X.powerset \ badBlack X).card ≤ (whiteSearches X).card := by
  let L := X.powerset \ badBlack X
  let U := (shapes o X).filter (fun T => (fits X T).card = 1)
  have hsub (A : Finset G) (hA : A ∈ L) : A ⊆ X := mem_powerset.mp (mem_sdiff.mp hA).1
  have hinj : L.card ≤ U.card := by
    refine card_le_card_of_inj_on o.norm ?_ ?_
    · intro A hA
      obtain ⟨hne,hfit⟩ := fixed_subsets_fits o hn hA
      have hh : o.norm A ∈ shapes o X := mem_image.mpr
        ⟨A,mem_subsets.mpr ⟨hne,hsub A hA⟩,rfl⟩
      refine mem_filter.mpr ⟨hh,?_⟩
      rw [Anchor.norm,fits_shift hne,shift_card,hfit,card_singleton]
    · intro A ha B hb h
      obtain ⟨hne,hfit⟩ := fixed_subsets_fits o hn ha
      obtain ⟨z,hz⟩ := (o.same hne).mp h
      have hZ : z ∈ fits X A := (fits_iff hne).mpr (hz.symm ▸ hsub B hb)
      rw [hfit,mem_singleton] at hZ
      rw [hZ,shift_zero] at hz
      exact hz
  rw [whiteSearches_start_count X o]
  apply hinj.trans
  calc
    U.card = ∑ _T ∈ U,1 := by simp
    _ ≤ ∑ T ∈ U,(White.gap X T).card := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hs,he⟩ := mem_filter.mp hT
      have hh := (White.half hs).2.mpr he
      rw [card_byStart hs,he] at hh
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

end

end Grid
