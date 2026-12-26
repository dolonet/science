import Grid.ComplexityRecognition
import Grid.IsolationDNF
import Grid.Dictionary

/-!
# Section 7.2. Theorem 16, candidate from a succinct DNF

A cleaned finite DNF is a set of consistent terms with both supports in X.
The empty DNF, constant-one term and a missing colour are allowed. The
extremes below are read from the terms, without enumerating the truth table.
-/
namespace Grid.Succinct
open Finset Recognition
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E : Finset G} {D : Finset (Term G)} {t : Term G}

def Clean (X : Finset G) (D : Finset (Term G)) : Prop :=
  ∀ t ∈ D, t.pos ⊆ X ∧ t.neg ⊆ X ∧ Disjoint t.pos t.neg

def AtMost (D : Finset (Term G)) (d : ℕ) : Prop :=
  ∀ t ∈ D, t.width ≤ d

noncomputable def models (X : Finset G) (D : Finset (Term G)) : Finset (Finset G) := by
  classical
  exact X.powerset.filter (fun E => ∃ t ∈ D, t.holds E)

theorem mem_models : E ∈ models X D ↔ E ⊆ X ∧ ∃ t ∈ D, t.holds E := by
  classical
  simp [models]

theorem Clean.min_model (h : Clean X D) (ht : t ∈ D) : t.pos ∈ models X D :=
  mem_models.mpr ⟨(h t ht).1,t,ht,Subset.rfl,(h t ht).2.2.symm⟩

theorem Clean.max_model (h : Clean X D) (ht : t ∈ D) : X \ t.neg ∈ models X D :=
  mem_models.mpr ⟨sdiff_subset _ _,t,ht,Finset.subset_sdiff.mpr
    ⟨(h t ht).1,(h t ht).2.2⟩,Finset.disjoint_sdiff⟩

def lightest (D : Finset (Term G)) (side : Term G → Finset G) : Finset (Finset G) :=
  (D.filter (fun t => ∀ s ∈ D, (side t).card ≤ (side s).card)).image side

theorem mem_lightest (D : Finset (Term G)) (side : Term G → Finset G) :
    E ∈ lightest D side ↔ ∃ t ∈ D, side t = E ∧
        ∀ s ∈ D, (side t).card ≤ (side s).card := by
  simp only [lightest,mem_image,mem_filter]
  constructor
  · rintro ⟨t,⟨ht,hc⟩,rfl⟩
    exact ⟨t,ht,rfl,hc⟩
  · rintro ⟨t,ht,rfl,hc⟩
    exact ⟨t,⟨ht,hc⟩,rfl⟩

theorem lower_from_terms (h : Clean X D) :
    lowerList (models X D) = lightest D Term.pos := by
  ext E
  rw [mem_lower,mem_lightest]
  constructor
  · rintro ⟨he,hc⟩
    obtain ⟨_,t,ht,hh⟩ := mem_models.mp he
    have et := eq_of_subset_of_card_le hh.1 (hc _ (h.min_model ht))
    subst E
    exact ⟨t,ht,rfl,fun _ hs => hc _ (h.min_model hs)⟩
  · rintro ⟨t,ht,rfl,hc⟩
    refine ⟨h.min_model ht,?_⟩
    intro E he
    obtain ⟨_,s,hs,hh⟩ := mem_models.mp he
    exact (hc s hs).trans (card_le_card hh.1)

theorem upper_from_terms (h : Clean X D) :
    upperList X (models X D) = lightest D Term.neg := by
  ext W
  rw [mem_upper,mem_lightest]
  constructor
  · rintro ⟨E,he,rfl,hc⟩
    obtain ⟨hs,t,ht,hh⟩ := mem_models.mp he
    have heq : E = X \ t.neg := eq_of_subset_of_card_le
      (Finset.subset_sdiff.mpr ⟨hs,hh.2.symm⟩) (hc _ (h.max_model ht))
    subst E
    refine ⟨t,ht,(Finset.sdiff_sdiff_eq_self (h t ht).2.1).symm,?_⟩
    intro s h'
    have hcomp := hc _ (h.max_model h')
    rw [card_sdiff (h s h').2.1,card_sdiff (h t ht).2.1] at hcomp
    have := card_le_card (h t ht).2.1
    omega
  · rintro ⟨t,ht,rfl,hc⟩
    refine ⟨_,h.max_model ht,(Finset.sdiff_sdiff_eq_self (h t ht).2.1).symm,?_⟩
    intro E he
    obtain ⟨hs,s,h',hh⟩ := mem_models.mp he
    have he' : E ⊆ X \ s.neg := Finset.subset_sdiff.mpr ⟨hs,hh.2.symm⟩
    refine (card_le_card he').trans ?_
    rw [card_sdiff (h s h').2.1,card_sdiff (h t ht).2.1]
    exact Nat.sub_le_sub_left (hc s h') _

theorem mask_width (h : Clean X D) (hv : Valid X A B T)
    (he : models X D = table X A B T) (ht : t ∈ D) :
    (A ∪ B).card ≤ t.width := by
  have ha := ((theorem1_weights hv).2.2 _ (he ▸ h.min_model ht)).1
  have hb := ((theorem1_weights hv).2.2 _ (he ▸ h.max_model ht)).2
  rw [card_sdiff (h t ht).2.1] at hb
  obtain ⟨v,hw⟩ := hv.active
  have hb' := card_le_card (hv.white hw)
  rw [shift_card] at hb'
  rw [card_union_of_disjoint hv.sep,Term.width]
  omega

def terms (A B T : Finset G) : Finset (Term G) :=
  T.image (fun v => ⟨shift A v,shift B v⟩)

theorem terms_eq (X A B T : Finset G) :
    models X (terms A B T) = table X A B T := by
  ext E
  rw [mem_models,mem_table]
  simp [terms,Grid.Search,Term.holds,Matches]

theorem terms_clean (h : Valid X A B T) : Clean X (terms A B T) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  exact ⟨h.black hv,h.white hv,shift_disjoint h.sep _⟩

theorem terms_narrow (h : Clean X D) (hv : Valid X A B T) (d : ℕ)
    (hw : AtMost D d) (he : models X D = table X A B T) :
    AtMost (terms A B T) d := by
  obtain ⟨s,hs⟩ := hv.active
  have ha := hv.black_mem hs
  rw [← he] at ha
  obtain ⟨_,t,ht,_⟩ := mem_models.mp ha
  intro r hr
  obtain ⟨v,_,rfl⟩ := mem_image.mp hr
  change (shift A v).card + (shift B v).card ≤ d
  rw [shift_card,shift_card,← card_union_of_disjoint hv.sep]
  exact (mask_width h hv he ht).trans (hw t ht)

theorem extracted (o : Anchor G) (h : Clean X D) (hv : Valid X A B T)
    (hn : o.loc (A ∪ B) = 0) (he : models X D = table X A B T) :
    recover o (lightest D Term.pos) (lightest D Term.neg) = (A,B,T) := by
  rw [← lower_from_terms h,← upper_from_terms h,he]
  exact recover_table o hv hn

/-- Recognition of one figure, without any restriction on width. -/
theorem one_figure (h : Clean X D) (U : Finset G) (hu : U.Nonempty) :
    models X D = figure X U ↔
      (∀ t ∈ D, t.pos ∪ t.neg = X) ∧ D.image Term.pos = figure X U := by
  have complete (hc : ∀ t ∈ D, t.pos ∪ t.neg = X) :
      models X D = D.image Term.pos := by
    ext E
    constructor
    · intro he
      obtain ⟨hs,t,ht,hh⟩ := mem_models.mp he
      refine mem_image.mpr ⟨t,ht,Subset.antisymm hh.1 ?_⟩
      intro i hi
      have hi' := hs hi
      rw [← hc t ht] at hi'
      exact (mem_union.mp hi').resolve_right (fun hj => disjoint_left.mp hh.2 hj hi)
    · intro he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact h.min_model ht
  constructor
  · intro he
    have weight : ∀ E ∈ models X D, E.card = U.card := by
      intro E hh
      rw [he] at hh
      obtain ⟨_,v,rfl⟩ := (mem_figure hu).mp hh
      exact shift_card _ _
    have hc : ∀ t ∈ D, t.pos ∪ t.neg = X := by
      intro t ht
      refine eq_of_subset_of_card_le (union_subset (h t ht).1 (h t ht).2.1) ?_
      rw [card_union_of_disjoint (h t ht).2.2]
      have h1 := weight _ (h.min_model ht)
      have h2 := weight _ (h.max_model ht)
      rw [card_sdiff (h t ht).2.1] at h2
      omega
    exact ⟨hc,(complete hc).symm.trans he⟩
  · exact fun H => (complete H.1).trans H.2

end Grid.Succinct

