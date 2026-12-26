import Grid.SignedMonoSearch
import Grid.WhiteProbability

/-! Invariance of a one-sign DNF can be tested on one extremal support
per term and displacement. The test for dictionary membership additionally
requires the DNF to reject the empty support. -/
namespace Grid.SignedMono
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X E : Finset G} {D : Finset (Term G)} {t : Term G} {z : G}

def positiveTest (X : Finset G) (D : Finset (Term G)) : Prop :=
  ∀ t ∈ D, ∀ z ∈ displacements X, shift t.pos z ⊆ X →
    ∃ s ∈ D, s.pos ⊆ shift t.pos z

/-- Largest support satisfying a negative term whose translate still fits. -/
def largestSupport (X : Finset G) (t : Term G) (z : G) : Finset G :=
  (X \ t.neg) ∩ shift X (-z)

def negativeTest (X : Finset G) (D : Finset (Term G)) : Prop :=
  ∀ t ∈ D, ∀ z ∈ displacements X,
    ∃ s ∈ D, Disjoint s.neg (shift (largestSupport X t z) z)

def translationTest (p : Polarity) (X : Finset G) (D : Finset (Term G)) : Prop :=
  match p with
  | .positive => positiveTest X D
  | .negative => negativeTest X D

private theorem actual_displacement (hE : E ⊆ X) (hn : E.Nonempty)
    (hz : shift E z ⊆ X) : z ∈ displacements X := by
  obtain ⟨x,hx⟩ := hn
  exact mem_disp.mpr ⟨x+z,hz (shifted hx z),x,hE hx,by simp [add_comm]⟩

private theorem largest_fits (X : Finset G) (t : Term G) (z : G) :
    shift (largestSupport X t z) z ⊆ X := by
  intro x hx
  have hh := (mem_inter.mp (mem_shift.mp hx)).2
  simpa [sub_neg_eq_add,sub_add_cancel] using mem_shift.mp hh

private theorem subset_largest (hE : E ⊆ X) (hz : shift E z ⊆ X) (ht : t.holds E) :
    E ⊆ largestSupport X t z := by
  intro y hy
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hE hy,fun h => disjoint_left.mp ht.2 h hy⟩,
    mem_shift.mpr (by simpa [sub_neg_eq_add] using hz (shifted hy z))⟩

theorem positive_invariance (hc : Clean X D) (hm : OneSign .positive D) :
    White.Closed X (models X D) ↔ positiveTest X D := by
  constructor
  · intro h t ht z _ hz
    obtain ⟨_,s,hs,hh⟩ := mem_models.mp (h t.pos (hc.min_model ht) z hz)
    exact ⟨s,hs,hh.1⟩
  · intro h E he z hz
    obtain ⟨hEX,t,ht,hholds⟩ := mem_models.mp he
    rcases E.eq_empty_or_nonempty with hE | hE
    · simpa [hE,shift] using he
    have hu := shift_subset hholds.1 z
    obtain ⟨s,hs,hsub⟩ := h t ht z (actual_displacement hEX hE hz) (hu.trans hz)
    have hzero : s.neg = ∅ := hm s hs
    exact mem_models.mpr ⟨hz,s,hs,hsub.trans hu,by simp [hzero]⟩

theorem negative_invariance (hm : OneSign .negative D) :
    White.Closed X (models X D) ↔ negativeTest X D := by
  constructor
  · intro h t ht z _
    let U := largestSupport X t z
    have hzero : t.pos = ∅ := hm t ht
    have hU : U ∈ models X D := by
      refine mem_models.mpr ⟨(inter_subset_left _ _).trans (sdiff_subset _ _),t,ht,by simp [hzero],?_⟩
      exact disjoint_sdiff.mono_right (inter_subset_left _ _)
    obtain ⟨_,s,hs,hholds⟩ := mem_models.mp (h U hU z (largest_fits X t z))
    exact ⟨s,hs,hholds.2⟩
  · intro h E he z hz
    obtain ⟨hEX,t,ht,hholds⟩ := mem_models.mp he
    rcases E.eq_empty_or_nonempty with hE | hE
    · simpa [hE,shift] using he
    obtain ⟨s,hs,hsd⟩ := h t ht z (actual_displacement hEX hE hz)
    have hzero : s.pos = ∅ := hm s hs
    exact mem_models.mpr ⟨hz,s,hs,by simp [hzero],
      hsd.mono_right (shift_subset (subset_largest hEX hz hholds) z)⟩

theorem one_sign_invariance (hc : Clean X D) {p : Polarity} (hm : OneSign p D) :
    White.Closed X (models X D) ↔ translationTest p X D := by
  cases p
  · exact positive_invariance hc hm
  · exact negative_invariance hm

theorem reject_empty :
    ∅ ∉ models X D ↔ ∀ t ∈ D, t.pos.Nonempty := by
  constructor
  · intro hn t ht
    refine nonempty_iff_ne_empty.mpr fun hz => hn ?_
    exact mem_models.mpr ⟨empty_subset _,t,ht,by simp [Term.holds,hz]⟩
  · intro hn he
    obtain ⟨_,t,ht,hholds⟩ := mem_models.mp he
    obtain ⟨x,hx⟩ := hn t ht
    exact not_mem_empty x (hholds.1 hx)

theorem one_sign_dictionary (hc : Clean X D) {p : Polarity} (hm : OneSign p D) :
    Dictionary X (models X D) ↔
      (∀ t ∈ D, t.pos.Nonempty) ∧ translationTest p X D := by
  rw [dictionary_invariant (fun _ he => (mem_models.mp he).1)]
  change (∅ ∉ models X D ∧ White.Closed X (models X D)) ↔ _
  rw [reject_empty,one_sign_invariance hc hm]

theorem negative_dictionary (hc : Clean X D) (hm : OneSign .negative D) :
    Dictionary X (models X D) ↔ D = ∅ := by
  rw [one_sign_dictionary hc hm]
  constructor
  · rintro ⟨h,_⟩
    by_contra hn
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hn
    exact (h t ht).ne_empty (hm t ht)
  · rintro rfl
    simp [translationTest,negativeTest]

end Grid.SignedMono
