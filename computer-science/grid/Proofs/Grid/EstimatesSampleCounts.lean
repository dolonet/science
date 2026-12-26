import Grid.EstimatesDeletion

/-! # Corollary 14. Identifying the three samples of searches -/

namespace Grid.Estimates
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n h : ι → ℤ}

theorem places_multiple (hh : h ∈ screen n) : 1 < places n h ↔ h ≠ n := by
  constructor
  · intro hm he
    simp [he,places,volume] at hm
  intro he
  obtain ⟨i,_,hu⟩ := sub_shorten hh he
  have hi := (mem_screen.mp hu i).2
  rw [shorten_same] at hi
  have hd : 0 < deficits n h i := Int.lt_toNat.mpr (by simp; omega)
  rw [places_by_deficits hh,← mul_prod_erase _ _ (mem_univ i)]
  have hp := prod_pos (f:=fun i => deficits n h i+1) (s:=univ.erase i)
    (fun _ _ => Nat.succ_pos _)
  exact lt_of_lt_of_le (by omega : 1 < deficits n h i + 1)
    (Nat.le_mul_of_pos_right _ hp)

theorem sample_numerator (hn : ∀ i, 1 ≤ n i) :
    (sample (screen n) ∩ good (screen n)).card + spanningBlack n = (good (screen n)).card := by
  let X := screen n
  let s := shapes (axes ι) X
  have hu : n ∈ screen n := mem_screen.mpr fun i => ⟨hn i,le_rfl⟩
  have hm : masks n ⊆ s := by rw [masks_eq_fiber hu]; exact filter_subset _ _
  have he : movableShapes (axes ι) X = s \ masks n := by
    ext D
    rw [movableShapes,mem_filter,mem_sdiff,masks_eq_fiber hu,mem_filter]
    apply and_congr_right
    intro hd
    rw [fits_card (shape_bounds hd) (by
      rw [masks_eq_fiber (shape_bounds hd)]; exact mem_filter.mpr ⟨hd,rfl⟩),
      places_multiple (shape_bounds hd)]
    simp [hd]
  let w := fun D => (whites X D (fits X D)).card
  have hw : spanningBlack n = ∑ D ∈ masks n, w D := by
    apply sum_congr rfl
    intro D hd
    have hs := hm hd
    obtain ⟨hne,_,hf⟩ := mem_shapes.mp hs
    have hb := (masks_iff.mp hd).2.2
    dsimp only [w,X]
    rw [card_whites hs (full_choice hs),double_fits hne hf,shape_hull hs,hb,box_card]
  rw [good_movable (axes ι),hw]
  change (∑ D ∈ movableShapes (axes ι) X, w D) + ∑ D ∈ masks n, w D = _
  rw [he,sum_sdiff hm,good_as_union (axes ι),
    card_biUnion (fun _ ha _ hp hne =>
      disj_whites ha hp (full_choice ha) (full_choice hp) (Or.inl hne))]

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

theorem single_shift_shape (o : Anchor G) (hx : X.Nonempty) :
    o.norm {0} ∈ shapes o X := by
  obtain ⟨x,hx⟩ := hx
  have hu : o.norm ({x} : Finset G) = o.norm {0} := by
    simpa [shift] using o.norm_shift (singleton_nonempty 0) x
  rw [← hu]
  exact mem_image.mpr ⟨{x},mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hx⟩,rfl⟩

theorem one_start_disjoint (o : Anchor G) (hx : X.Nonempty) :
    Disjoint (sample X ∩ good X) (byStart X (o.norm {0})) := by
  apply disjoint_left.mpr
  intro f hf hs
  obtain ⟨hm,hg⟩ := mem_inter.mp hf
  obtain ⟨A,B,T,h,eq⟩ := (mem_sample.mp hm).1
  obtain ⟨ha,hT⟩ := (theorem4_simple o h).mp (eq ▸ (mem_good.mp hg).2)
  have hc := (movable_black h ha).mp (eq ▸ (mem_sample.mp hm).2)
  rw [← hT] at hc
  have ht := single_shift_shape o hx
  obtain ⟨P,Q,k,eq'⟩ := (mem_start ht).mp hs
  obtain ⟨z,_,_,eT⟩ := table_alignment o h k (eq.symm.trans eq')
  rw [eT,shift_card,Anchor.norm,shift_card,card_singleton] at hc
  exact lt_irrefl _ hc

theorem sample_upper (o : Anchor G) (hx : X.Nonempty) :
    (sample X ∩ good X).card + 3^X.card ≤ (searches X).card+1 := by
  have ht := single_shift_shape o hx
  have hs : (sample X ∩ good X) ∪ byStart X (o.norm {0}) ⊆ searches X := by
    intro f hf
    rcases mem_union.mp hf with h | h
    · exact mem_searches.mpr (mem_good.mp (mem_inter.mp h).2).1
    rw [start_union o]
    exact mem_biUnion.mpr ⟨_,ht,h⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint (one_start_disjoint o hx),card_byStart ht,
      Anchor.norm,fits_shift (singleton_nonempty _),shift_card,fits_one,shift_card] at hc
  omega

/-- Exactly one unrepresentable search lies outside the movable sample,
namely the test which accepts only the empty image. -/
theorem one_failure (o : Anchor G) (hx : 1 < X.card) :
    searches X \ (sample X ∪ good X) = {{(∅ : Finset G)}} := by
  ext f
  rw [mem_sdiff,mem_singleton,mem_union,mem_searches,mem_sample,mem_good]
  constructor
  · rintro ⟨hf,hex⟩
    have hm : ¬ Movable X f := fun hm => hex (Or.inl ⟨hf,hm⟩)
    have hg : ¬ Dictionary X f := fun hg => hex (Or.inr ⟨hf,hg⟩)
    obtain ⟨A,B,T,h,rfl⟩ := hf
    rcases A.eq_empty_or_nonempty with ha | ha
    · subst A
      ext E
      rw [mem_singleton]
      constructor
      · intro he
        by_contra hn
        obtain ⟨x,hx'⟩ := nonempty_iff_ne_empty.mpr hn
        obtain ⟨hs,v,hv,_,hw⟩ := mem_table.mp he
        have h1 : ({x} : Finset G) ⊆ E := singleton_subset_iff.mpr hx'
        exact hm ⟨{x},mem_table.mpr ⟨h1.trans hs,v,hv,by simp,hw.mono_right h1⟩,
          singleton_nonempty _,by rwa [fits_one,shift_card]⟩
      · rintro rfl
        obtain ⟨v,hv⟩ := h.active
        simpa using h.black_mem hv
    · have hp : (fits X A).card ≤ 1 := not_lt.mp fun ht => hm ((movable_black h ha).mpr ht)
      have ht := h.active.card_pos
      exact False.elim (hg ((theorem4_simple o h).mpr
        ⟨ha,eq_of_subset_of_card_le (h.allowed.trans (h.fitsBlack ha)) (by omega)⟩))
  · rintro rfl
    have he := singleton_search (card_pos.mp (by omega : 0 < X.card)) (empty_subset _)
    refine ⟨he,?_⟩
    rintro (⟨_,E,hE,hn,_⟩|⟨_,hg⟩)
    · have : E = ∅ := mem_singleton.mp hE
      exact hn.ne_empty this
    obtain ⟨A,B,T,h,hf⟩ := he
    have ha := ((theorem4_simple o h).mp (hf ▸ hg)).1
    obtain ⟨v,hv⟩ := h.active
    have hb := h.black_mem hv
    rw [← hf,mem_singleton] at hb
    exact (nonempty_shift.mpr ha).ne_empty hb

theorem sample_denominator (hn : ∀ i, 1 ≤ n i) (hx : 1 < volume n) :
    (sample (screen n)).card + spanningBlack n + 1 = (searches (screen n)).card := by
  let X := screen n
  have hc : 1 < X.card := by dsimp only [X]; rwa [screen_card]
  have hs : sample X ∪ good X ⊆ searches X := by
    intro f hf
    rcases mem_union.mp hf with h | h
    · exact mem_searches.mpr (mem_sample.mp h).1
    · exact mem_searches.mpr (mem_good.mp h).1
  have h := card_sdiff_add_card_eq_card hs
  rw [one_failure (axes ι) hc,card_singleton] at h
  have hu := card_union_add_card_inter (sample X) (good X)
  have he : (sample X ∩ good X).card + spanningBlack n = (good X).card := sample_numerator hn
  change (sample X).card + spanningBlack n + 1 = (searches X).card
  omega

end Grid.Estimates
