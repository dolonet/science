import Grid.IsolationApproximation
import Grid.Enumeration

/-!
# Section 5. Whole figures and dictionaries on arbitrary finite windows

A Boolean function is its finite family of accepted supports. Disjunction
is union. Equality of dictionaries means equality of these families.
-/

namespace Grid.Classes
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A P E : Finset G} {D f : Finset (Finset G)} {o : Anchor G}

/-- All truth tables on the given window. -/
def universeOf (X : Finset G) := X.powerset.powerset

/-- All dictionaries of a finite class of rules, including the empty one. -/
def unions (F : Finset (Finset (Finset G))) :=
  F.powerset.image (fun d => d.biUnion id)

/-- Whole-figure dictionaries indexed by normalized shapes. -/
def dictionaries (o : Anchor G) (X : Finset G) :=
  (shapes o X).powerset.image (fun p => p.biUnion (figure X))

theorem card_universe (X : Finset G) : (universeOf X).card = 2^(2^X.card) := by
  rw [universeOf,card_powerset,card_powerset]

theorem normalize (o : Anchor G) (hd : D ⊆ subsets X) :
    (D.image o.norm).biUnion (figure X) = D.biUnion (figure X) := by
  ext E
  rw [mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    rw [Anchor.norm,figure_eq (mem_subsets.mp (hd hu)).1] at he
    exact ⟨U,hu,he⟩
  · rintro ⟨U,hu,he⟩
    exact ⟨_,mem_image_of_mem o.norm hu,by
      rw [Anchor.norm,figure_eq (mem_subsets.mp (hd hu)).1]; exact he⟩

theorem mem_dictionaries : f ∈ dictionaries o X ↔ Dictionary X f := by
  constructor
  · intro hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨D,hd,e,_⟩ := Approximation.realize o (mem_powerset.mp hp)
    exact ⟨D,fun U hu => mem_subsets.mp (hd hu),by rw [← e,normalize o hd]⟩
  · rintro ⟨D,hd,rfl⟩
    have hs : D ⊆ subsets X := fun U hu => mem_subsets.mpr (hd U hu)
    exact mem_image.mpr ⟨_,mem_powerset.mpr (image_subset_image hs),normalize o hs⟩

theorem active_shapes (o : Anchor G) (hd : D ⊆ shapes o X) :
    (D.biUnion (figure X)).image o.norm = D := by
  obtain ⟨V,hv,e,_⟩ := Approximation.realize o hd
  rw [← e,normalize o hv]
  ext A
  constructor
  · intro h
    obtain ⟨E,he,rfl⟩ := mem_image.mp h
    exact ((Approximation.covered o hv).mp he).2
  · intro h
    obtain ⟨E,he,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨E,(Approximation.covered o hv).mpr
      ⟨hv he,mem_image_of_mem _ he⟩,rfl⟩

theorem card_dictionaries (o : Anchor G) (X : Finset G) :
    (dictionaries o X).card = 2^(figures o X).card := by
  rw [dictionaries,window_count_figures,card_image_of_injOn,card_powerset]
  intro p hp q hq e
  exact (active_shapes o (mem_powerset.mp hp)).symm.trans
    ((congrArg (Finset.image o.norm) e).trans (active_shapes o (mem_powerset.mp hq)))

theorem figures_sub (o : Anchor G) (X : Finset G) : figures o X ⊆ dictionaries o X := by
  intro f hf
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨{A},mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp⟩

theorem dictionaries_sub (o : Anchor G) (X : Finset G) :
    dictionaries o X ⊆ universeOf X := by
  intro f hf
  obtain ⟨D,hd,rfl⟩ := mem_dictionaries.mp hf
  apply mem_powerset.mpr
  intro E he
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp he
  exact mem_powerset.mpr ((mem_figure (hd A ha).1).mp he).1

theorem full_sub (X : Finset G) : fullSearches X ⊆ searches X := by
  intro f hf
  obtain ⟨A,B,T,h,rfl,_⟩ := mem_full.mp hf
  exact mem_searches.mpr ⟨A,B,T,h,rfl⟩

theorem searches_sub (X : Finset G) : searches X ⊆ universeOf X := by
  intro f hf
  obtain ⟨A,B,T,_,rfl⟩ := mem_searches.mp hf
  exact mem_powerset.mpr fun _ he => mem_powerset.mpr (mem_table.mp he).1

theorem good_eq (o : Anchor G) (X : Finset G) :
    dictionaries o X ∩ searches X = good X := by
  ext f
  rw [mem_inter,mem_dictionaries,mem_searches,mem_good,and_comm]

theorem full_good (o : Anchor G) (X : Finset G) :
    dictionaries o X ∩ fullSearches X = good X := by
  ext f
  rw [mem_inter,mem_dictionaries,mem_good]
  constructor
  · exact fun h => ⟨mem_searches.mp (full_sub X h.2),h.1⟩
  · rintro ⟨⟨A,B,T,h,rfl⟩,hd⟩
    exact ⟨hd,mem_full.mpr ⟨A,B,T,h,rfl,((theorem4 o h).mp hd).2.1⟩⟩

theorem good_card (o : Anchor G) (X : Finset G) :
    (dictionaries o X ∩ fullSearches X).card =
      ∑ A ∈ shapes o X, 2^((fits X (fits X A)).card - A.card) := by
  rw [full_good,window_count_good o]

theorem unions_all {F : Finset (Finset (Finset G))}
    (hs : F ⊆ universeOf X) (sing : ∀ E ⊆ X, {E} ∈ F) : unions F = universeOf X := by
  ext f
  constructor
  · intro h
    obtain ⟨D,hd,rfl⟩ := mem_image.mp h
    apply mem_powerset.mpr
    intro E he
    obtain ⟨A,ha,he⟩ := mem_biUnion.mp he
    exact mem_powerset.mp (hs (mem_powerset.mp hd ha)) he
  · intro h
    refine mem_image.mpr ⟨f.image singleton,mem_powerset.mpr ?_,?_⟩
    · intro A ha
      obtain ⟨E,he,rfl⟩ := mem_image.mp ha
      exact sing E (mem_powerset.mp (mem_powerset.mp h he))
    · ext E
      simp

end Grid.Classes

