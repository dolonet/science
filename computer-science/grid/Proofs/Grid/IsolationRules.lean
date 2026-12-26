import Grid.IsolationPatterns

/-!
# Supplement to Section 5. Testing the five membership bits on a normalized rule
-/

namespace Grid.Classes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {D A T : Finset (ι → ℤ)} {f : Finset (Finset (ι → ℤ))}

noncomputable def rule (n : ι → ℤ) (D A T : Finset (ι → ℤ)) :=
  table (screen n) A (D \ A) T

theorem rule_valid (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) :
    Valid (screen n) A (D \ A) T :=
  mask_valid (b:=false) hd ht (mem_powerset.mpr ha)

theorem rule_search (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) :
    rule n D A T ∈ searches (screen n) :=
  mem_searches.mpr ⟨_,_,_,rule_valid hd ha ht,rfl⟩

theorem rule_full (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) :
    rule n D A T ∈ fullSearches (screen n) ↔ T = fits (screen n) D := by
  constructor
  · intro hm
    have e := family_masks (axes ι) (screen n) true
    simp only [if_true] at e
    rw [e] at hm
    obtain ⟨P,hp,hf⟩ := mem_biUnion.mp hm
    obtain ⟨⟨B,S⟩,hbs,eq⟩ := mem_image.mp hf
    obtain ⟨hb,hs⟩ := mem_product.mp hbs
    have he : S = fits (screen n) P := mem_singleton.mp hs
    subst S
    obtain ⟨rfl,_,he⟩ := mask_unique (b:=false) hd hp (mem_powerset.mpr ha)
      ht hb (full_choice hp) eq.symm
    exact he
  · intro e
    exact mem_full.mpr ⟨_,_,_,rule_valid hd ha ht,rfl,by rw [union_sdiff_of_subset ha,e]⟩

theorem rule_patch (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) :
    rule n D A T ∈ patches n ↔ T = fits (screen n) D ∧ hull D = D := by
  constructor
  · intro hm
    obtain ⟨h,hh,B,hb,eq⟩ := mem_patches.mp hm
    have hp := box_in_shapes hh
    obtain ⟨rfl,_,he⟩ := mask_unique (b:=false) hd hp (mem_powerset.mpr ha)
      ht (mem_powerset.mpr hb) (full_choice hp) eq
    exact ⟨he,by rw [shape_hull hp,(masks_iff.mp (box_mem hh)).2.2]⟩
  · rintro ⟨rfl,eq⟩
    rw [shape_hull hd] at eq
    exact mem_patches.mpr ⟨_,shape_bounds hd,A,by rwa [eq],by unfold patch; rw [eq];rfl⟩

theorem rule_dictionary (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) :
    rule n D A T ∈ dictionaries (axes ι) (screen n) ↔
      A.Nonempty ∧ T = fits (screen n) D ∧ hull A = hull D := by
  rw [mem_dictionaries,rule,theorem4_rectangle (rule_valid hd ha ht),union_sdiff_of_subset ha]

theorem rule_small (hd : D ∈ shapes (axes ι) (screen n)) (ha : A ⊆ D)
    (ht : T ∈ subsets (fits (screen n) D)) (lt : D.card < (screen n).card) :
    rule n D A T ∉ figures (axes ι) (screen n) := by
  intro hf
  obtain ⟨P,hp,eq⟩ := mem_image.mp hf
  have hv := rule_valid hd ha ht
  obtain ⟨v,hv'⟩ := hv.active
  have uniform : ∀ F ∈ rule n D A T, F.card = P.card := by
    intro F hF
    rw [← eq] at hF
    obtain ⟨_,z,rfl⟩ := (mem_figure (mem_shapes.mp hp).1).mp hF
    exact shift_card .. 
  have h₁ := uniform _ (hv.black_mem hv')
  have h₂ := uniform _ (hv.white_mem hv')
  rw [shift_card] at h₁
  rw [card_sdiff (hv.white hv'),shift_card,card_sdiff ha] at h₂
  have le := card_le_card ha
  omega

theorem mem_rules (b : Bool) :
    f ∈ (if b then fullSearches (screen n) else searches (screen n)) ↔
      ∃ D ∈ shapes (axes ι) (screen n), ∃ A ⊆ D, ∃ T ∈ subsets (fits (screen n) D),
        f = rule n D A T ∧ (b = true → T = fits (screen n) D) := by
  constructor
  · intro hf
    rw [family_masks (axes ι) _ b] at hf
    obtain ⟨D,hd,hf⟩ := mem_biUnion.mp hf
    obtain ⟨⟨A,T⟩,hat,eq⟩ := mem_image.mp hf
    obtain ⟨ha,ht⟩ := mem_product.mp hat
    refine ⟨D,hd,A,mem_powerset.mp ha,T,mem_subsets.mpr (choices_ok hd ht),eq.symm,?_⟩
    intro eb
    subst b
    exact mem_singleton.mp ht
  · rintro ⟨D,hd,A,ha,T,ht,rfl,e⟩
    cases b
    · exact rule_search hd ha ht
    · exact (rule_full hd ha ht).mpr (e rfl)

end Grid.Classes

