import Grid.Black

/-! The dual sum counts functions by the shape of the set of starts. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T U S P Q D : Finset G} {o : Anchor G} {f : Finset (Finset G)}

noncomputable def colourings (X T D : Finset G) :=
  D.powerset.image (fun A => table X A (D \ A) T)

noncomputable def byStart (X T : Finset G) :=
  (subsets (fits X T)).biUnion (colourings X T)

theorem start_valid (ht : T ∈ shapes o X) (hd : D ∈ subsets (fits X T))
    (ha : A ∈ D.powerset) : Valid X A (D \ A) T := by
  obtain ⟨hne,hs⟩ := mem_subsets.mp hd
  have he := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
  have nt := (mem_shapes.mp ht).1
  exact ⟨disjoint_sdiff,by rwa [he], nt, fun v hv => by rw [he]; exact (dual_fits nt).mp hs v hv⟩

theorem start_unique (ht : T ∈ shapes o X) (hs : S ∈ shapes o X)
    (hd : D ∈ subsets (fits X T)) (hu : U ∈ subsets (fits X S))
    (ha : A ∈ D.powerset) (hp : P ∈ U.powerset)
    (eq : table X A (D \ A) T = table X P (U \ P) S) :
    T = S ∧ D = U ∧ A = P := by
  obtain ⟨z,ep,eq',et⟩ := table_alignment o (start_valid ht hd ha) (start_valid hs hu hp) eq
  have ez := (mem_shapes.mp ht).2.1
  rw [et,o.move _ (mem_shapes.mp hs).1,(mem_shapes.mp hs).2.1,zero_add] at ez
  subst z
  rw [shift_zero] at ep et eq'
  have e := Finset.union_sdiff_of_subset (mem_powerset.mp ha)
  have e' := Finset.union_sdiff_of_subset (mem_powerset.mp hp)
  exact ⟨et,by rw [← e,← e',eq',ep],ep.symm⟩

theorem card_byStart (ht : T ∈ shapes o X) :
    (byStart X T).card = 3^(fits X T).card - 1 := by
  have dis : ∀ D ∈ subsets (fits X T), ∀ U ∈ subsets (fits X T), D ≠ U →
      Disjoint (colourings X T D) (colourings X T U) := by
    intro D hd U hu hne
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨P,hp,eq⟩ := mem_image.mp hg
    exact hne (start_unique ht ht hd hu ha hp eq.symm).2.1
  have e : ∀ D ∈ subsets (fits X T), (colourings X T D).card = 2^D.card := by
    intro D hd
    unfold colourings
    rw [card_image_of_injOn,card_powerset]
    intro A ha P hp eq
    exact (start_unique ht ht hd hd ha hp eq).2.2
  rw [byStart,card_biUnion dis,sum_congr rfl e,subsets]
  have z := sum_pow_mul_eq_add_pow (2:ℕ) 1 (fits X T)
  simp only [one_pow,mul_one] at z
  rw [← add_sum_erase _ _ (show (∅ : Finset G) ∈ (fits X T).powerset by simp)] at z
  simp only [card_empty,pow_zero] at z
  rw [show (2:ℕ)+1=3 by rfl] at z
  omega

theorem start_disjoint (ht : T ∈ shapes o X) (hs : S ∈ shapes o X) (hne : T ≠ S) :
    Disjoint (byStart X T) (byStart X S) := by
  apply disjoint_left.mpr
  intro f hf hg
  obtain ⟨D,hd,hf⟩ := mem_biUnion.mp hf
  obtain ⟨U,hu,hg⟩ := mem_biUnion.mp hg
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨P,hp,eq⟩ := mem_image.mp hg
  exact hne (start_unique ht hs hd hu ha hp eq.symm).1

theorem mem_start (ht : T ∈ shapes o X) :
    f ∈ byStart X T ↔ ∃ A B, Valid X A B T ∧ f = table X A B T := by
  constructor
  · intro hm
    obtain ⟨D,hd,hc⟩ := mem_biUnion.mp hm
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact ⟨_,_,start_valid ht hd ha,rfl⟩
  · rintro ⟨A,B,h,rfl⟩
    refine mem_biUnion.mpr ⟨A ∪ B,mem_subsets.mpr ⟨h.mask,(dual_fits h.active).mpr h.fits⟩,
      mem_image.mpr ⟨A,mem_powerset.mpr (subset_union_left ..),?_⟩⟩
    have e : (A ∪ B) \ A = B := by
      ext a; simp only [mem_sdiff,mem_union]
      exact ⟨fun t => t.1.resolve_left t.2,fun t => ⟨Or.inr t,disjoint_left.mp h.sep.symm t⟩⟩
    simp [e]

theorem start_union (o : Anchor G) (X : Finset G) :
    searches X = (shapes o X).biUnion (byStart X) := by
  ext f
  rw [mem_searches,mem_biUnion]
  constructor
  · rintro ⟨A,B,T,h,rfl⟩
    have k := h.rebase (o.loc T)
    have ht : o.norm T ∈ shapes o X := mem_shapes.mpr
      ⟨k.active,o.loc_norm h.active,k.mask.mono ((dual_fits k.active).mpr k.fits)⟩
    exact ⟨_,ht,(mem_start ht).mpr ⟨_,_,k,(rebase_table ..).symm⟩⟩
  · rintro ⟨T,ht,hf⟩
    obtain ⟨A,B,h,rfl⟩ := (mem_start ht).mp hf
    exact ⟨_,_,_,h,rfl⟩

theorem dual_count (o : Anchor G) (X : Finset G) :
    (searches X).card = ∑ T ∈ shapes o X, (3^(fits X T).card - 1) := by
  rw [start_union o,card_biUnion (fun _ ht _ hs => start_disjoint ht hs)]
  exact sum_congr rfl fun _ ht => card_byStart ht

end Grid

