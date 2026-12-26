import Grid.Dictionary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Counting distinct functions. A representative is chosen only after identifying
the quantity to normalize (mask, black support or set of allowed shifts). -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U V S P Q : Finset G} {v : G} {f : Finset (Finset G)}
variable {o : Anchor G}

def subsets (X : Finset G) := X.powerset.erase ∅

theorem mem_subsets : U ∈ subsets X ↔ U.Nonempty ∧ U ⊆ X := by
  simp [subsets,nonempty_iff_ne_empty]

theorem card_subsets (X : Finset G) : (subsets X).card = 2^X.card - 1 := by
  unfold subsets
  rw [card_erase_of_mem (by simp),card_powerset]

def shapes (o : Anchor G) (X : Finset G) := (subsets X).image o.norm

theorem mem_shapes : U ∈ shapes o X ↔ U.Nonempty ∧ o.loc U = 0 ∧ (fits X U).Nonempty := by
  constructor
  · intro hu
    obtain ⟨E,he,rfl⟩ := mem_image.mp hu
    obtain ⟨hne,hs⟩ := mem_subsets.mp he
    have hu : (o.norm E).Nonempty := nonempty_shift.mpr hne
    exact ⟨hu,o.loc_norm hne,o.loc E,(fits_iff hu).mpr (by simpa [Anchor.norm] using hs)⟩
  · rintro ⟨hu,hl,v,hv⟩
    refine mem_image.mpr ⟨shift U v,mem_subsets.mpr ⟨nonempty_shift.mpr hu,(fits_iff hu).mp hv⟩,?_⟩
    rw [o.norm_shift hu, Anchor.norm,hl,neg_zero,shift_zero]

theorem Valid.rebase (h : Valid X A B T) (z : G) :
    Valid X (shift A z) (shift B z) (shift T (-z)) := by
  refine ⟨shift_disjoint h.sep _,by rw [← shift_union]; exact nonempty_shift.mpr h.mask,
    nonempty_shift.mpr h.active,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  rw [← shift_union,shift_shift]
  simpa [add_comm,add_assoc,add_left_comm] using h.fits u hu

theorem rebase_table (X A B T : Finset G) (z : G) :
    table X (shift A z) (shift B z) (shift T (-z)) = table X A B T := by
  ext E
  rw [mem_table,mem_table,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact ⟨u,hu,by simpa [Matches,add_assoc,add_left_comm,add_comm] using h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨_,shifted hu (-z),by simpa [Matches,add_assoc,add_left_comm,add_comm] using h⟩

theorem normals (o : Anchor G) (h : IsSearch X f) :
    ∃ A B T, Valid X A B T ∧ f = table X A B T ∧ o.loc (A ∪ B) = 0 := by
  obtain ⟨A,B,T,h,rfl⟩ := h
  exact ⟨_,_,_,h.rebase (-o.loc (A ∪ B)),(rebase_table ..).symm, by
    rw [← shift_union,o.move _ h.mask,add_neg_self]⟩

noncomputable def searches (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact X.powerset.powerset.filter (IsSearch X)

@[simp] theorem mem_searches : f ∈ searches X ↔ IsSearch X f := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨A,B,T,_,rfl⟩ := h
  exact mem_powerset.mpr (fun E he => mem_powerset.mpr (mem_table.mp he).1)

noncomputable def fullSearches (X : Finset G) : Finset (Finset (Finset G)) := by
  classical
  exact (searches X).filter (fun f => ∃ A B T, Valid X A B T ∧ f = table X A B T ∧ T = fits X (A ∪ B))

theorem mem_full : f ∈ fullSearches X ↔
    ∃ A B T, Valid X A B T ∧ f = table X A B T ∧ T = fits X (A ∪ B) := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨A,B,T,h,rfl,_⟩ := h
  exact mem_searches.mpr ⟨_,_,_,h,rfl⟩

theorem fits_shift (hu : U.Nonempty) (z : G) :
    fits X (shift U z) = shift (fits X U) (-z) := by
  ext v
  rw [fits_iff (nonempty_shift.mpr hu),shift_shift,mem_shift,fits_iff hu,sub_neg_eq_add,add_comm z]

def choices (X D : Finset G) (full : Bool) :=
  if full then {fits X D} else subsets (fits X D)

theorem choices_ok {D : Finset G} {b : Bool} (hd : D ∈ shapes o X) (ht : T ∈ choices X D b) :
    T.Nonempty ∧ T ⊆ fits X D := by
  cases b
  · exact mem_subsets.mp ht
  · have eq : T = fits X D := mem_singleton.mp ht
    rw [eq]
    exact ⟨(mem_shapes.mp hd).2.2,Subset.rfl⟩

theorem mask_valid {D : Finset G} {b : Bool} (hd : D ∈ shapes o X)
    (ht : T ∈ choices X D b) (ha : A ∈ D.powerset) :
    Valid X A (D \ A) T := by
  obtain ⟨hne,hs⟩ := choices_ok hd ht
  have he := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
  exact ⟨disjoint_sdiff,by rw [he]; exact (mem_shapes.mp hd).1, hne,fun v hv => by
    rw [he]; exact (fits_iff (mem_shapes.mp hd).1).mp (hs hv)⟩

noncomputable def byMask (X D : Finset G) (full : Bool) :=
  (D.powerset ×ˢ choices X D full).image (fun p => table X p.1 (D \ p.1) p.2)

theorem mask_unique {D D' : Finset G} {b : Bool}
    (hd : D ∈ shapes o X) (he : D' ∈ shapes o X)
    (ha : A ∈ D.powerset) (ht : T ∈ choices X D b)
    (hp : P ∈ D'.powerset) (hs : S ∈ choices X D' b)
    (eq : table X A (D \ A) T = table X P (D' \ P) S) :
    D = D' ∧ A = P ∧ T = S := by
  have u := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
  have w := Finset.union_sdiff_of_subset (mem_powerset.mp hp)
  obtain ⟨rfl,hb,rfl⟩ := theorem1_recovery o (mask_valid hd ht ha) (mask_valid he hs hp)
    (by rw [u]; exact (mem_shapes.mp hd).2.1) (by rw [w]; exact (mem_shapes.mp he).2.1)
    (by rw [eq]) (by rw [eq])
  exact ⟨by rw [← u,← w,hb],rfl,rfl⟩

theorem card_mask {D : Finset G} (hd : D ∈ shapes o X) (b : Bool) :
    (byMask X D b).card = 2 ^ D.card * (if b then 1 else 2 ^ (fits X D).card - 1) := by
  unfold byMask
  rw [card_image_of_injOn,card_product,card_powerset]
  · cases b <;> simp [choices,card_subsets]
  · rintro ⟨A,T⟩ h₁ ⟨P,S⟩ h₂ eq
    obtain ⟨ha,ht⟩ := mem_product.mp h₁
    obtain ⟨hp,hs⟩ := mem_product.mp h₂
    exact Prod.ext (mask_unique hd hd ha ht hp hs eq).2.1 (mask_unique hd hd ha ht hp hs eq).2.2

theorem mask_disjoint {D D' : Finset G} (hd : D ∈ shapes o X) (he : D' ∈ shapes o X)
    (hne : D ≠ D') (b : Bool) : Disjoint (byMask X D b) (byMask X D' b) := by
  apply disjoint_left.mpr
  intro f h₁ h₂
  obtain ⟨⟨A,T⟩,hm,rfl⟩ := mem_image.mp h₁
  obtain ⟨⟨P,S⟩,hn,eq⟩ := mem_image.mp h₂
  obtain ⟨ha,ht⟩ := mem_product.mp hm
  obtain ⟨hp,hs⟩ := mem_product.mp hn
  exact hne (mask_unique hd he ha ht hp hs eq.symm).1

theorem mem_family (b : Bool) :
    f ∈ (if b then fullSearches X else searches X) ↔
    ∃ A B T, Valid X A B T ∧ f = table X A B T ∧ (b = true → T = fits X (A ∪ B)) := by
  cases b
  · simp [IsSearch]
  · simp [mem_full]

theorem family_masks (o : Anchor G) (X : Finset G) (b : Bool) :
    (if b then fullSearches X else searches X) = (shapes o X).biUnion (fun D => byMask X D b) := by
  ext f
  rw [mem_family,mem_biUnion]
  constructor
  · rintro ⟨A,B,T,h,rfl,hb⟩
    let z := -o.loc (A ∪ B)
    let L := shift A z
    let R := shift B z
    let S := shift T (-z)
    have k : Valid X L R S := h.rebase z
    have hn : L ∪ R ∈ shapes o X := mem_shapes.mpr ⟨k.mask,by
      change o.loc (shift A z ∪ shift B z) = 0
      rw [← shift_union, o.move _ h.mask]; exact add_neg_self _,
      k.active.mono k.allowed⟩
    have c : S ∈ choices X (L ∪ R) b := by
      unfold choices
      split
      · rename_i e
        apply mem_singleton.mpr
        change shift T (-z) = fits X (shift A z ∪ shift B z)
        rw [← shift_union, fits_shift h.mask, hb e]
      · exact mem_subsets.mpr ⟨k.active,k.allowed⟩
    refine ⟨_,hn,mem_image.mpr ⟨(L,S),mem_product.mpr ⟨mem_powerset.mpr (subset_union_left ..),c⟩,?_⟩⟩
    have ee : (L ∪ R) \ L = R := by
      ext a; simp only [mem_sdiff,mem_union]
      exact ⟨fun t => t.1.resolve_left t.2,fun t => ⟨Or.inr t,disjoint_left.mp k.sep.symm t⟩⟩
    change table X L ((L ∪ R) \ L) S = _
    rw [ee]; exact rebase_table .. 
  · rintro ⟨D,hd,hf⟩
    obtain ⟨⟨A,T⟩,hm,rfl⟩ := mem_image.mp hf
    obtain ⟨ha,ht⟩ := mem_product.mp hm
    refine ⟨_,_,_,mask_valid hd ht ha,rfl,?_⟩
    intro eb
    rw [Finset.union_sdiff_of_subset (mem_powerset.mp ha)]
    subst b
    exact mem_singleton.mp ht

theorem window_count_search (o : Anchor G) (X : Finset G) :
    (searches X).card = ∑ D ∈ shapes o X, 2^D.card * (2^(fits X D).card - 1) := by
  have e := family_masks o X false
  simp only [Bool.false_eq_true, if_false] at e
  rw [e, card_biUnion (fun _ hd _ he hne => mask_disjoint hd he hne false)]
  exact sum_congr rfl fun D hd => card_mask hd false

theorem window_count_full (o : Anchor G) (X : Finset G) :
    (fullSearches X).card = ∑ D ∈ shapes o X, 2^D.card := by
  have e := family_masks o X true
  simp only [if_true] at e
  rw [e, card_biUnion (fun _ hd _ he hne => mask_disjoint hd he hne true)]
  exact sum_congr rfl fun D hd => by simp [card_mask hd]

end Grid

