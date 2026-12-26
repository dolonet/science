import Grid.SuccinctCostWitness

/-! Term containment decides implication between two cleaned DNFs whose
literals all have the same sign. The search test uses the existing
candidate descriptions and never needs to enumerate their models. -/
namespace Grid.SignedMono
open Finset Succinct SuccinctCost
open Isolation (Term)
open Complexity (Mode)

inductive Polarity where
  | positive
  | negative

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D C : Finset (Term G)}

def support (p : Polarity) (term : Term G) : Finset G :=
  match p with
  | .positive => term.pos
  | .negative => term.neg

def OneSign (p : Polarity) (D : Finset (Term G)) : Prop :=
  ∀ t ∈ D, match p with
    | .positive => t.neg = ∅
    | .negative => t.pos = ∅

/-- Each antecedent term implies some consequent term. -/
def Covers (p : Polarity) (D C : Finset (Term G)) : Prop :=
  ∀ t ∈ D, ∃ s ∈ C, support p s ⊆ support p t

theorem positive_subset (hD : Clean X D) (hC : OneSign .positive C) :
    models X D ⊆ models X C ↔ Covers .positive D C := by
  constructor
  · intro h t ht
    obtain ⟨_,s,hs,hh⟩ := mem_models.mp (h (hD.min_model ht))
    exact ⟨s,hs,hh.1⟩
  · intro h E hE
    obtain ⟨hEX,t,ht,hholds⟩ := mem_models.mp hE
    obtain ⟨s,hs,hsub⟩ := h t ht
    have hz : s.neg = ∅ := hC s hs
    exact mem_models.mpr ⟨hEX,s,hs,hsub.trans hholds.1,by simp [hz]⟩

theorem negative_subset (hD : Clean X D) (hC : Clean X C) (hmono : OneSign .negative C) :
    models X D ⊆ models X C ↔ Covers .negative D C := by
  constructor
  · intro h t ht
    obtain ⟨_,s,hs,hh⟩ := mem_models.mp (h (hD.max_model ht))
    refine ⟨s,hs,?_⟩
    intro x hx
    by_contra hn
    exact disjoint_left.mp hh.2 hx (mem_sdiff.mpr ⟨(hC s hs).2.1 hx,hn⟩)
  · intro h E hE
    obtain ⟨hEX,t,ht,hholds⟩ := mem_models.mp hE
    obtain ⟨s,hs,hsub⟩ := h t ht
    have hz : s.pos = ∅ := hmono s hs
    exact mem_models.mpr ⟨hEX,s,hs,by simp [hz],hholds.2.mono_left hsub⟩

theorem models_equivalent (hD : Clean X D) (hC : Clean X C) {p : Polarity}
    (hmonD : OneSign p D) (hmonC : OneSign p C) :
    models X D = models X C ↔ Covers p D C ∧ Covers p C D := by
  have one {D C : Finset (Term G)} (hD : Clean X D) (hC : Clean X C)
      (hm : OneSign p C) : models X D ⊆ models X C ↔ Covers p D C := by
    cases p
    · exact positive_subset hD hm
    · exact negative_subset hD hC hm
  constructor
  · intro h
    exact ⟨(one hD hC hmonC).mp (h ▸ Subset.rfl),
      (one hC hD hmonD).mp (h ▸ Subset.rfl)⟩
  · rintro ⟨h₁,h₂⟩
    exact Subset.antisymm ((one hD hC hmonC).mpr h₁) ((one hC hD hmonD).mpr h₂)

private theorem proposed_one_sign {p : Polarity} (hD : OneSign p D) (a b : ↥D)
    (T : Finset G) : OneSign p (terms a.val.pos b.val.neg T) := by
  intro t ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  cases p
  · have hb : b.val.neg = ∅ := hD b.val b.property
    change shift b.val.neg v = ∅
    simp [hb,shift]
  · have ha : a.val.pos = ∅ := hD a.val a.property
    change shift a.val.pos v = ∅
    simp [ha,shift]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {F : Finset (Term (ι → ℤ))}

/-- For each of the three search families, a finite test using the pair
of candidate supports, the original restrictions, and mutual term cover. -/
theorem one_sign_search (hc : Clean (screen n) F) {p : Polarity} (hF : OneSign p F)
    (m : Mode) :
    models (screen n) F ∈ Recognition.family n m ↔
      ∃ a : ↥F, ∃ b : ↥F,
        let A := a.val.pos
        let B := b.val.neg
        let T := starts (screen n) F A B
        admissible (screen n) m F A B ∧
          Covers p F (terms A B T) ∧ Covers p (terms A B T) F := by
  rw [candidates hc m]
  constructor
  · rintro ⟨a,b,ha,hEq⟩
    have hv := candidate_valid hc a.property b.property ha
    rw [← terms_eq] at hEq
    exact ⟨a,b,ha,(models_equivalent hc (terms_clean hv) hF (proposed_one_sign hF a b _)).mp hEq⟩
  · rintro ⟨a,b,ha,hCov⟩
    have hv := candidate_valid hc a.property b.property ha
    have he := (models_equivalent hc (terms_clean hv) hF (proposed_one_sign hF a b _)).mpr hCov
    rw [terms_eq] at he
    exact ⟨a,b,ha,he⟩

end Grid.SignedMono
