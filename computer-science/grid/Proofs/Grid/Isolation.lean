import Grid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Isolation of one placement and the essential cells

Grid, §2, Lemma 2 and the first assertion of Corollary 3.
Only the ordered additive group of cells is needed.
-/

namespace Grid.Isolation

open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X A B T U E : Finset G} {u x : G}

theorem memShift (a : G) (v : G) (ha : a ∈ U) : a + v ∈ shift U v :=
  mem_image.mpr ⟨a, ha, rfl⟩

theorem shiftSize (s : Finset G) (v : G) : (shift s v).card = s.card :=
  card_image_of_injective _ fun _ _ h => add_right_cancel h

theorem shiftUnion (s t : Finset G) (v : G) :
    shift (s ∪ t) v = shift s v ∪ shift t v := image_union _ _

theorem separates (h : Disjoint A B) (v : G) : Disjoint (shift A v) (shift B v) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  obtain ⟨b, hb, e⟩ := mem_image.mp hz'
  exact disjoint_left.mp h ha (add_right_cancel e ▸ hb)

theorem shiftUnique (h : U.Nonempty) {u v : G} (eq : shift U v ⊆ shift U u) :
    v = u := by
  rcases lt_trichotomy v u with hv|hv|hv
  · let p := U.min' h
    obtain ⟨a, ha, e⟩ := mem_image.mp (eq (memShift p v (min'_mem _ _)))
    have hh : p ≤ a := min'_le _ _ ha
    exact False.elim ((add_lt_add_of_le_of_lt hh hv).ne e.symm)
  · exact hv
  · let q := U.max' h
    obtain ⟨a, ha, e⟩ := mem_image.mp (eq (memShift q v (max'_mem _ _)))
    have hh : a ≤ q := le_max' _ _ ha
    exact False.elim ((add_lt_add_of_le_of_lt hh hv).ne e)

/-- Images compatible with the same assignment outside the specified cells. -/
def AgreeOff (D E F : Finset G) : Prop := ∀ x, x ∉ D → (x ∈ F ↔ x ∈ E)

/-- The chosen image realizes the placement, and under this exterior
assignment any matching placement must equal it. -/
structure Witness (X A B T : Finset G) (u : G) (E : Finset G) : Prop where
  fits : E ⊆ X
  realizes : Matches A B u E
  only : ∀ F, AgreeOff (shift (A ∪ B) u) E F →
    ∀ v ∈ T, Matches A B v F → v = u

/-- Lemma 2 with the exterior assignment given by a concrete witness. -/
theorem isolation (h : Valid X A B T) (hu : u ∈ T) :
    ∃ E, Witness X A B T u E := by
  let D := A ∪ B
  let p := D.min' h.mask
  let q := D.max' h.mask
  have hp : p ∈ D := min'_mem _ _
  have hq : q ∈ D := max'_mem _ _
  let outside := X.filter (fun z => (z < p + u ∧ p ∈ B) ∨ (q + u < z ∧ q ∈ B))
  let E := shift A u ∪ outside
  have inside : ∀ z ∈ shift D u, p + u ≤ z ∧ z ≤ q + u := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ⟨add_le_add_right (min'_le _ _ ha) _, add_le_add_right (le_max' _ _ ha) _⟩
  have pos : shift A u ⊆ shift D u := by
    rw [show D = A ∪ B from rfl, shiftUnion]
    exact subset_union_left _ _
  have neg : shift B u ⊆ shift D u := by
    rw [show D = A ∪ B from rfl, shiftUnion]
    exact subset_union_right _ _
  refine ⟨E, ?_, ⟨subset_union_left _ _, ?_⟩, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact h.fits u hu (pos hz)
    · exact (mem_filter.mp hz).1
  · apply disjoint_left.mpr
    intro z hz he
    rcases mem_union.mp he with he|he
    · exact disjoint_left.mp (separates h.sep u) he hz
    · have hzone := inside z (neg hz)
      rcases (mem_filter.mp he).2 with ho|ho
      · exact not_lt_of_ge hzone.1 ho.1
      · exact not_lt_of_ge hzone.2 ho.1
  · intro F hf v hv hm
    rcases lt_trichotomy v u with hvu|hvu|hvu
    · have lt := add_lt_add_left hvu p
      have off : p + v ∉ shift D u := fun hmem => not_lt_of_ge (inside _ hmem).1 lt
      have same := hf _ off
      rcases mem_union.mp hp with ha|hb
      · have he := same.mp (hm.1 (memShift p v ha))
        rcases mem_union.mp he with he|he
        · exact False.elim (off (pos he))
        · rcases (mem_filter.mp he).2 with ho|ho
          · exact False.elim (disjoint_left.mp h.sep ha ho.2)
          · have hpq : p ≤ q := min'_le _ _ hq
            exact False.elim (not_lt_of_ge (lt.le.trans (add_le_add_right hpq u)) ho.1)
      · have hvx := h.fits v hv (memShift p v hp)
        have he : p + v ∈ E := mem_union.mpr (.inr (mem_filter.mpr ⟨hvx, .inl ⟨lt,hb⟩⟩))
        exact False.elim (disjoint_left.mp hm.2 (memShift p v hb) (same.mpr he))
    · exact hvu
    · have lt := add_lt_add_left hvu q
      have off : q + v ∉ shift D u := fun hmem => not_lt_of_ge (inside _ hmem).2 lt
      have same := hf _ off
      rcases mem_union.mp hq with ha|hb
      · have he := same.mp (hm.1 (memShift q v ha))
        rcases mem_union.mp he with he|he
        · exact False.elim (off (pos he))
        · rcases (mem_filter.mp he).2 with ho|ho
          · have hpq : p ≤ q := min'_le _ _ hq
            exact False.elim (not_lt_of_ge ((add_le_add_right hpq u).trans lt.le) ho.1)
          · exact False.elim (disjoint_left.mp h.sep ha ho.2)
      · have hvx := h.fits v hv (memShift q v hq)
        have he : q + v ∈ E := mem_union.mpr (.inr (mem_filter.mpr ⟨hvx, .inr ⟨lt,hb⟩⟩))
        exact False.elim (disjoint_left.mp hm.2 (memShift q v hb) (same.mpr he))

theorem Witness.restrict (w : Witness X A B T u E) (hu : u ∈ T)
    {F : Finset G} (hf : AgreeOff (shift (A ∪ B) u) E F) :
    Search A B T F ↔ Matches A B u F := by
  constructor
  · rintro ⟨v,hv,m⟩
    exact w.only F hf v hv m ▸ m
  · exact fun m => ⟨u,hu,m⟩

theorem Witness.erase (w : Witness X A B T u E) (hx : x ∈ shift A u) :
    ¬ Search A B T (E.erase x) := by
  intro hs
  have hf : AgreeOff (shift (A ∪ B) u) E (E.erase x) := by
    intro z hz
    have ne : z ≠ x := by
      rintro rfl
      rw [shiftUnion] at hz
      exact hz (mem_union.mpr (.inl hx))
    simp [ne]
  rcases hs with ⟨v,hv,hm⟩
  have eq := w.only _ hf v hv hm
  subst v
  exact not_mem_erase x E (hm.1 hx)

theorem Witness.insertBlack (w : Witness X A B T u E) (hx : x ∈ shift B u) :
    ¬ Search A B T (insert x E) := by
  intro hs
  have hf : AgreeOff (shift (A ∪ B) u) E (insert x E) := by
    intro z hz
    have ne : z ≠ x := by
      rintro rfl
      rw [shiftUnion] at hz
      exact hz (mem_union.mpr (.inr hx))
    simp [ne]
  rcases hs with ⟨v,hv,hm⟩
  have eq := w.only _ hf v hv hm
  subst v
  exact disjoint_left.mp hm.2 hx (mem_insert_self _ _)


def Essential (X : Finset G) (f : Finset G → Prop) (x : G) : Prop :=
  ∃ E ⊆ X, ∃ F ⊆ X, AgreeOff {x} E F ∧ f E ∧ ¬ f F

def cells (D T : Finset G) : Finset G := T.biUnion (shift D)

theorem cellsIn (h : Valid X A B T) : cells (A ∪ B) T ⊆ X := by
  intro z hz
  obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hz
  exact h.fits v hv hm

/-- All essential variables, including both colours of the mask. -/
theorem essential_iff (h : Valid X A B T) :
    Essential X (Search A B T) x ↔ x ∈ cells (A ∪ B) T := by
  constructor
  · rintro ⟨E,_,F,_,hF,⟨v,hv,hm⟩,no⟩
    by_contra he
    have same : ∀ z ∈ shift (A ∪ B) v, (z ∈ F ↔ z ∈ E) := by
      intro z hz
      apply hF
      intro hz'
      have eq := mem_singleton.mp hz'
      subst z
      exact he (mem_biUnion.mpr ⟨v,hv,hz⟩)
    apply no
    refine ⟨v,hv,?_, disjoint_left.mpr ?_⟩
    · intro z hz
      exact (same z (by rw [shiftUnion]; exact mem_union.mpr (.inl hz))).mpr (hm.1 hz)
    · intro z hz hmem
      exact disjoint_left.mp hm.2 hz
        ((same z (by rw [shiftUnion]; exact mem_union.mpr (.inr hz))).mp hmem)
  · intro hx
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hx
    obtain ⟨E,w⟩ := isolation h hv
    have hxX := h.fits v hv hm
    rw [shiftUnion] at hm
    rcases mem_union.mp hm with hm|hm
    · refine ⟨E,w.fits,E.erase x, (erase_subset _ _).trans w.fits,?_,⟨v,hv,w.realizes⟩, w.erase hm⟩
      intro z hz
      have ne : z ≠ x := fun e => hz (mem_singleton.mpr e)
      simp [ne]
    · refine ⟨E,w.fits,insert x E, insert_subset hxX w.fits,?_,⟨v,hv,w.realizes⟩, w.insertBlack hm⟩
      intro z hz
      have ne : z ≠ x := fun e => hz (mem_singleton.mpr e)
      simp [ne]

/-- Counting the union of placement masks. -/
theorem cellBounds (h : Valid X A B T) :
    (A ∪ B).card + T.card - 1 ≤ (cells (A ∪ B) T).card ∧
    (cells (A ∪ B) T).card ≤ min X.card (T.card * (A ∪ B).card) := by
  let D := A ∪ B
  refine ⟨?_, le_min (card_le_card (cellsIn h)) ?_⟩
  · let u := T.min' h.active
    let q := D.max' h.mask
    have hu : u ∈ T := min'_mem _ _
    have hq : q ∈ D := max'_mem _ _
    let extra := (T.erase u).image (q + ·)
    have sub : shift D u ∪ extra ⊆ cells D T := by
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · exact mem_biUnion.mpr ⟨u,hu,hz⟩
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact mem_biUnion.mpr ⟨v,(mem_erase.mp hv).2,memShift _ _ hq⟩
    have sep : Disjoint (shift D u) extra := by
      refine disjoint_left.mpr ?_
      intro z hz he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      obtain ⟨a,ha,e⟩ := mem_image.mp hz
      obtain ⟨ne,ht⟩ := mem_erase.mp hv
      have lt : u < v := lt_of_le_of_ne (min'_le _ _ ht) (Ne.symm ne)
      have le : a ≤ q := le_max' _ _ ha
      exact (add_lt_add_of_le_of_lt le lt).ne e
    have ecard : extra.card = T.card - 1 :=
      (card_image_of_injective _ fun _ _ e => add_left_cancel e).trans (card_erase_of_mem hu)
    have hc := card_le_card sub
    rw [card_union_of_disjoint sep,shiftSize,ecard] at hc
    exact le_trans (Nat.sub_le_iff_le_add.mpr (by omega : D.card + T.card ≤
      D.card + (T.card - 1) + 1)) hc
  · exact card_biUnion_le.trans (le_of_eq (sum_const_nat fun i _ => shiftSize _ i))

end Grid.Isolation

