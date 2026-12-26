import Grid.SignedHorn

/-! Composition with the search-description and translation-witness tests. -/

namespace Grid.SignedHorn
open Finset Succinct Recognition
open Isolation (Term)

inductive Kind
  | horn
  | dualHorn

variable {G : Type} [DecidableEq G] {D D' : Finset (Term G)} {X : Finset G}

def Narrow (kind : Kind) (D : Finset (Term G)) : Prop :=
  match kind with
  | .horn => Horn D
  | .dualHorn => DualHorn D

def decideSat (kind : Kind) (X : Finset G) (D : Finset (Term G)) : Bool :=
  match kind with
  | .horn => solve X D
  | .dualHorn => solveDual X D

theorem decideSat_false {kind : Kind} (h : Narrow kind D) :
    decideSat kind X D = false ↔ ¬ SatCNF X D := by
  cases kind
  · exact solve_false h
  · exact solveDual_false h

/-- Adding the literals of a test term as unit constraints preserves both
classes, independently of the signs in that test term. -/
theorem force_narrow {kind : Kind} (t : Term G) (h : Narrow kind D) :
    Narrow kind (force t ∪ D) := by
  cases kind <;> intro u hu <;> rcases mem_union.mp hu with hf | hd
  · have hh := force_unit t u hf
    unfold Term.width at hh
    exact (Nat.le_add_left _ _).trans hh
  · exact h u hd
  · have hh := force_unit t u hf
    unfold Term.width at hh
    exact (Nat.le_add_right _ _).trans hh
  · exact h u hd

theorem compare_signed [AddCommGroup G] {kind : Kind} (h : Narrow kind D) (h' : Narrow kind D') :
    models X D = models X D' ↔
      (∀ t ∈ D, decideSat kind X (force t ∪ D') = false) ∧
      (∀ t ∈ D', decideSat kind X (force t ∪ D) = false) := by
  rw [← Succinct.compare_iff,Compare]
  simp only [decideSat_false (force_narrow _ h),decideSat_false (force_narrow _ h')]

section
variable [AddCommGroup G] {A B T : Finset G} {t : Term G}

theorem moved_narrow {kind : Kind} (h : Narrow kind D) (z : G) : Narrow kind (moved D z) := by
  cases kind <;> intro u hu <;> obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  · change (shift v.neg (-z)).card ≤ 1
    rw [shift_card]
    exact h v hv
  · change (shift v.pos (-z)).card ≤ 1
    rw [shift_card]
    exact h v hv

/-- Both one-sign cardinality bounds pass from each consistent input term to
the recovered mask. -/
theorem mask_sides (hc : Clean X D) (hv : Valid X A B T)
    (he : models X D = table X A B T) (ht : t ∈ D) :
    A.card ≤ t.pos.card ∧ B.card ≤ t.neg.card := by
  have ha := ((theorem1_weights hv).2.2 _ (he ▸ hc.min_model ht)).1
  have hb := ((theorem1_weights hv).2.2 _ (he ▸ hc.max_model ht)).2
  rw [card_sdiff (hc t ht).2.1] at hb
  obtain ⟨v,hu⟩ := hv.active
  have hh := card_le_card (hv.white hu)
  rw [shift_card] at hh
  exact ⟨ha,by omega⟩

theorem terms_narrow_signed {kind : Kind} (hc : Clean X D) (hv : Valid X A B T)
    (he : models X D = table X A B T) (h : Narrow kind D) :
    Narrow kind (terms A B T) := by
  obtain ⟨v,hv'⟩ := hv.active
  have ha := hv.black_mem hv'
  rw [← he] at ha
  obtain ⟨_,u,hu,_⟩ := mem_models.mp ha
  have hs := mask_sides hc hv he hu
  cases kind <;> intro t ht <;> obtain ⟨z,_,rfl⟩ := mem_image.mp ht
  · change (shift B z).card ≤ 1
    rw [shift_card]
    exact hs.2.trans (h u hu)
  · change (shift A z).card ≤ 1
    rw [shift_card]
    exact hs.1.trans (h u hu)

/-- The remaining logical test for a recovered search is a family of Horn
or dual-Horn decisions in both directions. -/
def verifySigned (kind : Kind) (o : Anchor G) (X : Finset G) (D : Finset (Term G))
    (restriction : Finset G → Finset G → Finset G → Prop) : Prop :=
  let (A,B,T) := recover o (lightest D Term.pos) (lightest D Term.neg)
  Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ restriction A B T ∧ Narrow kind (terms A B T) ∧
    (∀ t ∈ D, decideSat kind X (force t ∪ terms A B T) = false) ∧
    (∀ t ∈ terms A B T, decideSat kind X (force t ∪ D) = false)

theorem verifySigned_correct {kind : Kind} (o : Anchor G) (hc : Clean X D)
    (h : Narrow kind D) (r : Finset G → Finset G → Finset G → Prop) :
    verifySigned kind o X D r ↔ Recognized o X (models X D) r := by
  unfold verifySigned
  dsimp only
  constructor
  · generalize recover o (lightest D Term.pos) (lightest D Term.neg) = R
    obtain ⟨A,B,T⟩ := R
    rintro ⟨hv,hn,hr,hw,ht⟩
    exact ⟨A,B,T,hv,hn,hr,((compare_signed h hw).mpr ht).trans (terms_eq _ _ _ _)⟩
  · rintro ⟨A,B,T,hv,hn,hr,he⟩
    rw [extracted o hc hv hn he]
    have hw := terms_narrow_signed hc hv he h
    exact ⟨hv,hn,hr,hw,(compare_signed h hw).mp (he.trans (terms_eq _ _ _ _).symm)⟩

/-- For an invariant-function test the empty image can be omitted from
the witness search even when the input accepts it, since it is fixed by
every translation. -/
theorem closed_tests (X : Finset G) (D : Finset (Term G)) :
    (∀ E ∈ models X D, ∀ z, shift E z ⊆ X → shift E z ∈ models X D) ↔
      ∀ z ∈ displacements X, ∀ t ∈ D, ¬ SatCNF (X ∩ shift X (-z)) (force t ∪ moved D z) := by
  constructor
  · intro h z _ t ht hs
    obtain ⟨E,hE,hz,hh,hn⟩ := (translated_witness z).mp hs
    exact hn (h _ (mem_models.mpr ⟨hE,t,ht,hh⟩) _ hz)
  · intro h E he z hz
    rcases E.eq_empty_or_nonempty with rfl | hn
    · simpa using he
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨hE,t,ht,hh⟩ := mem_models.mp he
      have hd : z ∈ displacements X := mem_image.mpr
        ⟨(a+z,a),mem_product.mpr ⟨hz (shifted ha z),hE ha⟩,by simp⟩
      by_contra hb
      exact h z hd t ht ((translated_witness z).mpr ⟨E,hE,hz,hh,hb⟩)

theorem closed_signed {kind : Kind} (h : Narrow kind D) :
    (∀ E ∈ models X D, ∀ z, shift E z ⊆ X → shift E z ∈ models X D) ↔
      ∀ z ∈ displacements X, ∀ t ∈ D,
        decideSat kind (X ∩ shift X (-z)) (force t ∪ moved D z) = false := by
  rw [closed_tests]
  simp only [decideSat_false (force_narrow _ (moved_narrow h _))]

theorem dictionary_signed {kind : Kind} (h : Narrow kind D) :
    Dictionary X (models X D) ↔ (∀ t ∈ D, t.pos ≠ ∅) ∧
      ∀ z ∈ displacements X, ∀ t ∈ D,
        decideSat kind (X ∩ shift X (-z)) (force t ∪ moved D z) = false := by
  rw [figureDict_test]
  simp [mem_models,Term.holds,Finset.subset_empty,decideSat_false (force_narrow _ (moved_narrow h _))]

end

end Grid.SignedHorn
