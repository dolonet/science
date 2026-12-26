import Grid.ComplexityDNF

/-!
# Section 7.2. Theorem 16, reductions to 2-SAT

A clause is represented by its falsifying assignment. A forbidden term of
width at most two is a 2-CNF clause with repeated literals allowed. Variables
outside the indicated window are fixed to false, which is an assignment of
constants, not an extra quantifier. Force adds unit clauses. The reduction
also applies at unbounded width and then describes witnesses of failure.
-/
namespace Grid.Succinct
open Finset Recognition
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T E : Finset G} {D D' : Finset (Term G)} {t : Term G}

def SatCNF (X : Finset G) (C : Finset (Term G)) : Prop :=
  ∃ E ⊆ X, ∀ t ∈ C, ¬t.holds E

def force (t : Term G) : Finset (Term G) :=
  t.pos.image (fun i => (⟨∅,{i}⟩ : Term G)) ∪
  t.neg.image (fun i => (⟨{i},∅⟩ : Term G))

theorem force_iff : (∀ q ∈ force t, ¬q.holds E) ↔ t.holds E := by
  rw [force,Finset.forall_mem_union]
  simp [Term.holds,Finset.subset_iff,Finset.disjoint_left]

theorem force_count (t : Term G) : (force t).card ≤ t.width :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem force_unit (t : Term G) : AtMost (force t) 1 := by
  intro u hu
  rcases mem_union.mp hu with h|h
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    simp [Term.width]
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    simp [Term.width]

theorem test_width (t : Term G) (hw : AtMost D 2) : AtMost (force t ∪ D) 2 := by
  intro q hq
  rcases mem_union.mp hq with h|h
  · exact (force_unit t q h).trans (by decide)
  · exact hw _ h

theorem test_count (t : Term G) (D : Finset (Term G)) :
    (force t ∪ D).card ≤ t.width + D.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (force_count _) _)

theorem forced_sat :
    SatCNF X (force t ∪ D) ↔ ∃ E ⊆ X, t.holds E ∧ ∀ u ∈ D, ¬u.holds E := by
  simp only [SatCNF,Finset.forall_mem_union,force_iff]

theorem imply_iff (X : Finset G) (D D' : Finset (Term G)) :
    models X D ⊆ models X D' ↔ ∀ t ∈ D, ¬ SatCNF X (force t ∪ D') := by
  constructor
  · intro hs t ht hw
    obtain ⟨E,he,h,hn⟩ := forced_sat.mp hw
    obtain ⟨_,q,hq,hq'⟩ := mem_models.mp (hs (mem_models.mpr ⟨he,t,ht,h⟩))
    exact hn q hq hq'
  · intro h E he
    obtain ⟨hs,t,ht,hte⟩ := mem_models.mp he
    by_contra hn
    refine h t ht (forced_sat.mpr ⟨E,hs,hte,?_⟩)
    exact fun q hq hh => hn (mem_models.mpr ⟨hs,q,hq,hh⟩)

def Compare (X : Finset G) (D D' : Finset (Term G)) : Prop :=
  (∀ t ∈ D, ¬ SatCNF X (force t ∪ D')) ∧ (∀ t ∈ D', ¬ SatCNF X (force t ∪ D))

theorem compare_iff (X : Finset G) (D D' : Finset (Term G)) :
    Compare X D D' ↔ models X D = models X D' := by
  rw [Compare,← imply_iff,← imply_iff]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun e => ⟨e.le,e.ge⟩⟩

/-- All tests in both directions are 2-CNF when the supplied terms
and the extracted mask have width at most two. -/
theorem compare_width (h : AtMost D 2) (h' : AtMost D' 2) :
    (∀ t ∈ D, AtMost (force t ∪ D') 2 ∧ (force t ∪ D').card ≤ 2+D'.card) ∧
    (∀ t ∈ D', AtMost (force t ∪ D) 2 ∧ (force t ∪ D).card ≤ 2+D.card) :=
  ⟨fun t ht => ⟨test_width _ h',(test_count _ _).trans (Nat.add_le_add_right (h t ht) _)⟩,
   fun t ht => ⟨test_width _ h,(test_count _ _).trans (Nat.add_le_add_right (h' t ht) _)⟩⟩

def verifyDNF (o : Anchor G) (X : Finset G) (D : Finset (Term G))
    (restriction : Finset G → Finset G → Finset G → Prop) (d : ℕ) : Prop :=
  let (A,B,T) := recover o (lightest D Term.pos) (lightest D Term.neg)
  Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ restriction A B T ∧
    AtMost (terms A B T) d ∧ Compare X D (terms A B T)

theorem verifyDNF_correct (o : Anchor G) (h : Clean X D) (hw : AtMost D d)
    (r : Finset G → Finset G → Finset G → Prop) :
    verifyDNF o X D r d ↔ Recognized o X (models X D) r := by
  unfold verifyDNF
  dsimp only
  constructor
  · generalize recover o (lightest D Term.pos) (lightest D Term.neg) = C
    obtain ⟨A,B,T⟩ := C
    rintro ⟨hv,hn,hr,_,he⟩
    exact ⟨A,B,T,hv,hn,hr,((compare_iff _ _ _).mp he).trans (terms_eq _ _ _ _)⟩
  · rintro ⟨A,B,T,hv,hn,hr,he⟩
    rw [extracted o h hv hn he]
    exact ⟨hv,hn,hr,terms_narrow h hv _ hw he,(compare_iff _ _ _).mpr
      (he.trans (terms_eq _ _ _ _).symm)⟩

/-- The extra number of calls is bounded by the number of placements. -/
theorem compare_calls (h : Valid X A B T) (D : Finset (Term G)) :
    D.card + (terms A B T).card ≤ D.card + X.card :=
  Nat.add_le_add_left (card_image_le.trans (shifts_bound h)) _

def displacements (X : Finset G) : Finset G := (X ×ˢ X).image (fun p => p.1-p.2)
theorem displacement_bound (X : Finset G) :
    (displacements X).card ≤ X.card^2 := by
  unfold displacements
  apply card_image_le.trans
  rw [card_product,pow_two]

def moved (D : Finset (Term G)) (z : G) : Finset (Term G) :=
  D.image (fun t => ⟨shift t.pos (-z),shift t.neg (-z)⟩)

theorem move_holds (z : G) :
    (⟨shift t.pos (-z),shift t.neg (-z)⟩ : Term G).holds E ↔ t.holds (shift E z) := by
  unfold Term.holds
  rw [shift_subset_iff,neg_neg]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    simpa using shift_disjoint h z
  · intro h
    simpa using shift_disjoint h (-z)

theorem moved_width (hw : AtMost D d) (z : G) : AtMost (moved D z) d := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  simpa [Term.width] using hw q hq

theorem translated_witness (z : G) :
    SatCNF (X ∩ shift X (-z)) (force t ∪ moved D z) ↔
      ∃ E ⊆ X, shift E z ⊆ X ∧ t.holds E ∧ shift E z ∉ models X D := by
  rw [forced_sat]
  constructor
  · rintro ⟨E,he,ht,hn⟩
    obtain ⟨h1,h2⟩ := subset_inter_iff.mp he
    refine ⟨E,h1,shift_subset_iff.mpr h2,ht,?_⟩
    intro hm
    obtain ⟨_,q,hq,h⟩ := mem_models.mp hm
    exact hn _ (mem_image_of_mem _ hq) ((move_holds z).mpr h)
  · rintro ⟨E,he,hs,ht,hn⟩
    refine ⟨E,subset_inter he (shift_subset_iff.mp hs),ht,?_⟩
    intro q hq hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact hn (mem_models.mpr ⟨hs,u,hu,(move_holds z).mp hh⟩)

theorem figureDict_test (X : Finset G) (D : Finset (Term G)) :
    Grid.Dictionary X (models X D) ↔ ∅ ∉ models X D ∧
      ∀ z ∈ displacements X, ∀ t ∈ D,
        ¬ SatCNF (X ∩ shift X (-z)) (force t ∪ moved D z) := by
  rw [dictionary_invariant (fun _ he => (mem_models.mp he).1)]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro z _ t ht hs
    obtain ⟨E,hE,hz,hh,hn⟩ := (translated_witness z).mp hs
    exact hn (h _ (mem_models.mpr ⟨hE,t,ht,hh⟩) _ hz)
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro E hE z hz
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show E ≠ ∅ from fun heq => he (heq ▸ hE))
    obtain ⟨hs,t,ht,hh⟩ := mem_models.mp hE
    have hd : z ∈ displacements X := mem_image.mpr
      ⟨(i+z,i),mem_product.mpr ⟨hz (shifted hi z),hs hi⟩,by simp [add_comm]⟩
    by_contra hn
    exact h z hd t ht ((translated_witness z).mpr ⟨E,hs,hz,hh,hn⟩)

theorem figureDict_width (hw : AtMost D 2) (ht : t ∈ D) (z : G) :
    AtMost (force t ∪ moved D z) 2 ∧ (force t ∪ moved D z).card ≤ 2 + D.card :=
  ⟨test_width _ (moved_width hw _),(test_count _ _).trans
    (Nat.add_le_add (hw _ ht) card_image_le)⟩

end Grid.Succinct

