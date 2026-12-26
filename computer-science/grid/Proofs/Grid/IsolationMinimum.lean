import Grid.IsolationClasses

/-!
# Section 3. Minimum size and uniqueness for whole-figure dictionaries
-/

namespace Grid.Classes
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D f : Finset (Finset G)}

theorem normalized_dictionary (o : Anchor G) (hd : D ⊆ subsets X)
    (e : f = D.biUnion (figure X)) : f.image o.norm = D.image o.norm := by
  rw [e,← normalize o hd]
  exact active_shapes o (image_subset_image hd)

theorem minimum_lower (o : Anchor G) (hd : D ⊆ subsets X)
    (e : f = D.biUnion (figure X)) :
    (f.image o.norm).card ≤ D.card := by
  rw [normalized_dictionary o hd e]
  exact card_image_le

theorem minimum_unique (o : Anchor G) (hd : D ⊆ subsets X)
    (e : f = D.biUnion (figure X)) :
    (f.image o.norm).card = D.card ↔ Set.InjOn o.norm D := by
  rw [normalized_dictionary o hd e,card_image_iff]

theorem minimum_attained (o : Anchor G) (hf : Dictionary X f) :
    ∃ D, D ⊆ subsets X ∧ f = D.biUnion (figure X) ∧ D.card = (f.image o.norm).card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (show f ∈ dictionaries o X from mem_dictionaries.mpr hf)
  have hs := mem_powerset.mp hp
  obtain ⟨D,hd,e,hc⟩ := Approximation.realize o hs
  exact ⟨D,hd,by rw [← e,normalize o hd],by rw [active_shapes o hs,hc]⟩

theorem as_unions (o : Anchor G) (X : Finset G) :
    unions (figures o X) = dictionaries o X := by
  ext f
  constructor
  · intro hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    let p := (shapes o X).filter (fun A => figure X A ∈ d)
    refine mem_image.mpr ⟨p,mem_powerset.mpr (filter_subset _ _),?_⟩
    ext E
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨A,ha,he⟩
      exact ⟨_,(mem_filter.mp ha).2,he⟩
    · rintro ⟨g,hg,he⟩
      obtain ⟨A,ha,rfl⟩ := mem_image.mp (mem_powerset.mp hd hg)
      exact ⟨A,mem_filter.mpr ⟨ha,hg⟩,he⟩
  · intro hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨p.image (figure X),
      mem_powerset.mpr (image_subset_image (mem_powerset.mp hp)),?_⟩
    ext E
    simp

end Grid.Classes

