import Grid.EstimatesMultiple

/-! The two single-cell templates make the multiple-placement sample
nonempty on any window with at least two cells. -/
namespace Grid.Estimates
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

theorem sample_positive (o : Anchor G) (hx : 1 < X.card) :
    0 < (multipleSample X ∩ good X).card ∧ 0 < (multipleSample X).card ∧
    0 < (sample X).card ∧ 0 < (searches X).card := by
  have hn := card_pos.mp (by omega : 0 < X.card)
  have hv : Valid X {0} ∅ X := ⟨by simp,by simp,hn,by simp [shift]⟩
  have h := (several_iff o hv).mpr hx
  have hm := (multiple_sub o hx).1 h
  have hs := (mem_sample.mp hm).1
  have hg := mem_good.mpr ⟨hs,(theorem4_simple o hv).mpr
    ⟨singleton_nonempty _,by simp [fits_one]⟩⟩
  exact ⟨card_pos.mpr ⟨_,mem_inter.mpr ⟨h,hg⟩⟩,card_pos.mpr ⟨_,h⟩,
    card_pos.mpr ⟨_,hm⟩,card_pos.mpr ⟨_,mem_searches.mpr hs⟩⟩

theorem large_subsets (X : Finset G) :
    ((subsets X).filter (fun T => 1 < T.card)).card = 2^X.card-1-X.card := by
  let S := X.image fun v => ({v} : Finset G)
  have hs : S ⊆ subsets X := by
    intro T ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
  have he : (subsets X).filter (fun T => 1 < T.card) = subsets X \ S := by
    ext T
    rw [mem_filter,mem_sdiff,and_congr_right_iff]
    intro ht
    constructor
    · intro hc h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      simp at hc
    · intro h
      have hn := (mem_subsets.mp ht).1.card_pos
      by_contra he
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
      exact h (mem_image_of_mem _ (singleton_subset_iff.mp (mem_subsets.mp ht).2))
  have hc : S.card = X.card := card_image_of_injective _ (fun x y eq => by simpa using eq)
  have hmm := card_sdiff_add_card_eq_card hs
  rw [hc,card_subsets] at hmm
  rw [he,← hmm,Nat.add_sub_cancel]

theorem one_cell (o : Anchor G) (hx : X.Nonempty) :
    (byMask X (o.norm {0}) false ∩ multipleSample X).card = 2*(2^X.card-1-X.card) := by
  classical
  let D := o.norm {0}
  have hd : D ∈ shapes o X := single_shift_shape o hx
  let L := (choices X D false).filter (fun T => 1 < T.card)
  let code := fun p : (Finset G × Finset G) => table X p.1 (D \ p.1) p.2
  have he : byMask X D false ∩ multipleSample X = (D.powerset ×ˢ L).image code := by
    ext f
    constructor
    · intro h
      obtain ⟨hf,hm⟩ := mem_inter.mp h
      obtain ⟨⟨A,T⟩,hp,rfl⟩ := mem_image.mp hf
      obtain ⟨ha,ht⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨⟨A,T⟩,mem_product.mpr ⟨ha,mem_filter.mpr
        ⟨ht,(several_iff o (mask_valid hd ht ha)).mp hm⟩⟩,rfl⟩
    · intro h
      obtain ⟨⟨A,T⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨ha,ht⟩ := mem_product.mp hp
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      exact mem_inter.mpr ⟨mem_image.mpr ⟨⟨A,T⟩,mem_product.mpr ⟨ha,ht⟩,rfl⟩,
        (several_iff o (mask_valid hd ht ha)).mpr hm⟩
  have hl : L.card = 2^X.card-1-X.card := by
    simp only [L,choices,Bool.false_eq_true,if_false,D,Anchor.norm]
    rw [large_subsets,fits_shift (singleton_nonempty _),shift_card,fits_one,shift_card]
  rw [he,card_image_of_injOn,card_product,hl,card_powerset]
  · simp [D,Anchor.norm]
  rintro ⟨A,T⟩ h₁ ⟨P,S⟩ h₂ eq
  obtain ⟨ha,ht⟩ := mem_product.mp h₁
  obtain ⟨hp,hs⟩ := mem_product.mp h₂
  have r := mask_unique hd hd ha (mem_filter.mp ht).1 hp (mem_filter.mp hs).1 eq
  exact Prod.ext r.2.1 r.2.2

end Grid.Estimates
