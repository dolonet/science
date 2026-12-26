import Grid.Isolation

/-!
# The DNF bounds and the equality case

Terms are pairs of finite sets of variables, with arbitrary finite indices
for the terms. Equal terms at different indices count separately. Literal
multiplicities within terms are allowed via an upper bound on distinct width.
-/

namespace Grid.Isolation
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X A B T E : Finset G} {u : G}
variable {ι : Type} [DecidableEq ι] {I : Finset ι}

structure Term (G : Type) where
  pos : Finset G
  neg : Finset G
  deriving DecidableEq

def Term.holds (t : Term G) (E : Finset G) : Prop :=
  t.pos ⊆ E ∧ Disjoint t.neg E

def Term.width (t : Term G) : ℕ := t.pos.card + t.neg.card

def Term.extendsTerm (t s : Term G) : Prop := s.pos ⊆ t.pos ∧ s.neg ⊆ t.neg

theorem Term.impl {s t : Term G} (h : t.extendsTerm s) (ht : t.holds E) : s.holds E :=
  ⟨h.1.trans ht.1, disjoint_of_subset_left h.2 ht.2⟩

theorem Term.ext {s t : Term G} (hp : s.pos = t.pos) (hn : s.neg = t.neg) : s = t := by
  cases s
  cases t
  simp_all

theorem Term.same {s t : Term G} (h : t.extendsTerm s) (hw : t.width ≤ s.width) :
    t = s := by
  have hp := card_le_card h.1
  have hn := card_le_card h.2
  unfold Term.width at hw
  exact Term.ext (eq_of_subset_of_card_le h.1 (by omega)).symm
    (eq_of_subset_of_card_le h.2 (by omega)).symm

def placed (A B : Finset G) (v : G) : Term G := ⟨shift A v, shift B v⟩

def Implicant (X : Finset G) (f : Finset G → Prop) (s : Term G) : Prop :=
  ∀ E ⊆ X, s.holds E → f E

/-- Prime by inclusion among implicants. We will exhibit an accepted
image for each prime used in the theorem. -/
def Prime (X : Finset G) (f : Finset G → Prop) (s : Term G) : Prop :=
  Implicant X f s ∧ ∃ E ⊆ X, s.holds E ∧
  ∀ t, s.extendsTerm t → Implicant X f t → t = s

structure Represents (X A B T : Finset G) (I : Finset ι) (R : ι → Term G) : Prop where
  onScreen : ∀ i ∈ I, (R i).pos ∪ (R i).neg ⊆ X
  eval : ∀ E ⊆ X, Search A B T E ↔ ∃ i ∈ I, (R i).holds E

variable {R : ι → Term G}

theorem placementDNF (h : Valid X A B T) : Represents X A B T T (placed A B) := by
  constructor
  · intro v hv
    change shift A v ∪ shift B v ⊆ X
    rw [← shiftUnion]
    exact h.fits v hv
  · exact fun _ _ => Iff.rfl

theorem placedWidth (h : Disjoint A B) (v : G) :
    (placed A B v).width = (A ∪ B).card := by
  change (shift A v).card + (shift B v).card = _
  rw [shiftSize,shiftSize,card_union_of_disjoint h]

theorem placementCost (h : Valid X A B T) :
    ∑ u ∈ T, (placed A B u).width = T.card * (A ∪ B).card :=
  sum_const_nat fun u _ => placedWidth h.sep u

/-- A witness forces both positive and negative literals in any covering implicant. -/
theorem Witness.forces (w : Witness X A B T u E) (h : Valid X A B T) (hu : u ∈ T)
    {r : Term G} (hr : Implicant X (Search A B T) r) (he : r.holds E) :
    r.extendsTerm (placed A B u) := by
  constructor
  · intro z hz
    by_contra no
    apply w.erase hz
    apply hr _ ((erase_subset _ _).trans w.fits)
    refine ⟨?_,disjoint_of_subset_right (erase_subset _ _) he.2⟩
    intro x hx
    apply mem_erase.mpr
    exact ⟨fun e => no (e ▸ hx),he.1 hx⟩
  · intro z hz
    by_contra no
    apply w.insertBlack hz
    have hzX : z ∈ X := by
      apply h.fits u hu
      rw [shiftUnion]
      exact mem_union.mpr (.inr hz)
    apply hr _ (insert_subset hzX w.fits)
    refine ⟨he.1.trans (subset_insert _ _), disjoint_left.mpr ?_⟩
    intro x hx hf
    rcases mem_insert.mp hf with e|ex
    · exact no (e ▸ hx)
    · exact disjoint_left.mp he.2 hx ex

theorem placedImplicant (hu : u ∈ T) : Implicant X (Search A B T) (placed A B u) :=
  fun _ _ hm => ⟨u,hu,hm⟩

theorem uniquePrime (h : Valid X A B T) (hu : u ∈ T) (w : Witness X A B T u E) :
    Prime X (Search A B T) (placed A B u) ∧
    ∀ t, Prime X (Search A B T) t → t.holds E → t = placed A B u := by
  constructor
  · refine ⟨placedImplicant hu, E, w.fits, w.realizes, ?_⟩
    intro t ht hi
    have ht' := w.forces h hu hi (Term.impl ht w.realizes)
    exact Term.ext (Subset.antisymm ht.1 ht'.1) (Subset.antisymm ht.2 ht'.2)
  · rintro t ⟨hi,_,_,_,hp⟩ he
    exact (hp _ (w.forces h hu hi he) (placedImplicant hu)).symm

theorem Represents.implicant (r : Represents X A B T I R) {i : ι} (hi : i ∈ I) :
    Implicant X (Search A B T) (R i) :=
  fun F hF hm => (r.eval F hF).mpr ⟨i,hi,hm⟩

/-- A distinct covering term for every placement. -/
structure Assignment (X A B T : Finset G) (I : Finset ι) (R : ι → Term G)
    (j : G → ι) : Prop where
  toIndex : ∀ u ∈ T, j u ∈ I
  inj : Set.InjOn j T
  strong : ∀ u ∈ T, (R (j u)).extendsTerm (placed A B u)

theorem assignment (h : Valid X A B T) (r : Represents X A B T I R) :
    ∃ j, Assignment X A B T I R j := by
  classical
  have hx : ∀ u ∈ T, ∃ i ∈ I, ∃ E, Witness X A B T u E ∧ (R i).holds E := by
    intro u hu
    obtain ⟨E,w⟩ := isolation h hu
    obtain ⟨i,hi,he⟩ := (r.eval E w.fits).mp ⟨u,hu,w.realizes⟩
    exact ⟨i,hi,E,w,he⟩
  obtain ⟨u0,hu0⟩ := h.active
  let j := fun u => if hu : u ∈ T then Classical.choose (hx u hu)
    else Classical.choose (hx u0 hu0)
  have hj : ∀ u ∈ T, j u ∈ I ∧ ∃ E, Witness X A B T u E ∧ (R (j u)).holds E := by
    intro u hu
    simp only [j,dif_pos hu]
    exact Classical.choose_spec (hx u hu)
  have hstrong : ∀ u ∈ T, (R (j u)).extendsTerm (placed A B u) := by
    intro u hu
    obtain ⟨hi,E,w,he⟩ := hj u hu
    exact w.forces h hu (r.implicant hi) he
  refine ⟨j,fun u hu => (hj u hu).1,?_,hstrong⟩
  intro u hu v hv e
  obtain ⟨_,E,w,he⟩ := hj v hv
  apply w.only E (fun _ _ => Iff.rfl) u hu
  rw [← e] at he
  exact Term.impl (hstrong u hu) he

variable {j : G → ι}

theorem Assignment.image_sub (a : Assignment X A B T I R j) : T.image j ⊆ I :=
  image_subset_iff.mpr a.toIndex

theorem Assignment.size (a : Assignment X A B T I R j) : (T.image j).card = T.card :=
  card_image_iff.mpr a.inj

theorem Assignment.onto (a : Assignment X A B T I R j) (eq : I.card = T.card) :
    T.image j = I := eq_of_subset_of_card_le a.image_sub (by rw [eq,a.size])

theorem Assignment.cost (a : Assignment X A B T I R j) (h : Valid X A B T) :
    T.card * (A ∪ B).card ≤ ∑ i ∈ T.image j, (R i).width := by
  rw [sum_image (fun _ hx _ hy e => a.inj hx hy e), ← placementCost h]
  apply sum_le_sum
  intro u hu
  have ht := a.strong u hu
  exact Nat.add_le_add (card_le_card ht.1) (card_le_card ht.2)

/-- The mask cannot be empty, so no term of a representation has width zero. -/
theorem positiveWidth (h : Valid X A B T) (r : Represents X A B T I R) :
    ∀ i ∈ I, 0 < (R i).width := by
  intro i hi
  by_contra bad
  unfold Term.width at bad
  have hp := card_eq_zero.mp (show (R i).pos.card = 0 by omega)
  have hn := card_eq_zero.mp (show (R i).neg.card = 0 by omega)
  have yes : ∀ E ⊆ X, Search A B T E := by
    intro E hE
    apply r.implicant hi E hE
    simp [Term.holds,hp,hn]
  obtain ⟨u,hu⟩ := h.active
  obtain ⟨E,w⟩ := isolation h hu
  obtain ⟨x,hx⟩ := h.mask
  rcases mem_union.mp hx with hx|hx
  · exact w.erase (memShift _ _ hx) (yes _ ((erase_subset _ _).trans w.fits))
  · have hxX := h.fits u hu (memShift x u (mem_union.mpr (.inr hx)))
    exact w.insertBlack (memShift _ _ hx) (yes _ (insert_subset hxX w.fits))

/-- The two DNF minima in Corollary 3. -/
theorem dnf_bounds (h : Valid X A B T) (r : Represents X A B T I R) :
    T.card ≤ I.card ∧ T.card * (A ∪ B).card ≤ ∑ i ∈ I, (R i).width := by
  obtain ⟨j,a⟩ := assignment h r
  exact ⟨a.size ▸ card_le_card a.image_sub, (a.cost h).trans (sum_le_sum_of_subset a.image_sub)⟩

def Canonical (A B T : Finset G) (I : Finset ι) (R : ι → Term G) :=
  ∃ j : G → ι, Set.InjOn j T ∧ T.image j = I ∧ ∀ u ∈ T, R (j u) = placed A B u

/-- Equality in the bound on occurrences determines the DNF up to indexing.
The weight of a term may count a literal more than once. -/
theorem dnf_unique (h : Valid X A B T) (r : Represents X A B T I R)
    (c : ι → ℕ) (cw : ∀ i ∈ I, (R i).width ≤ c i)
    (eq : ∑ i ∈ I, c i = T.card * (A ∪ B).card) :
    Canonical A B T I R ∧ ∀ i ∈ I, (R i).width = c i := by
  have whole := le_antisymm (sum_le_sum cw)
    (eq.symm ▸ (dnf_bounds h r).2 : ∑ i ∈ I, c i ≤ ∑ i ∈ I, (R i).width)
  refine ⟨?_, (sum_eq_sum_iff_of_le cw).mp whole⟩
  obtain ⟨j,a⟩ := assignment h r
  have heq : ∑ i ∈ T.image j, (R i).width = T.card * (A ∪ B).card :=
    le_antisymm ((sum_le_sum_of_subset a.image_sub).trans (whole.trans eq).le) (a.cost h)
  have onto : T.image j = I := by
    apply Subset.antisymm a.image_sub
    by_contra bad
    have extra := sum_pos (fun i hi => positiveWidth h r i (mem_sdiff.mp hi).1)
      (sdiff_nonempty.mpr bad)
    have hsplit := sum_sdiff (f := fun i => (R i).width) a.image_sub
    rw [heq,whole,eq] at hsplit
    exact (Nat.ne_of_gt extra) (Nat.add_right_cancel (hsplit.trans (Nat.zero_add _).symm))
  refine ⟨j,a.inj,onto,?_⟩
  rw [sum_image (fun _ hx _ hy e => a.inj hx hy e), ← placementCost h] at heq
  have hw : ∀ u ∈ T, (placed A B u).width ≤ (R (j u)).width := by
    intro u hu
    have ht := a.strong u hu
    exact Nat.add_le_add (card_le_card ht.1) (card_le_card ht.2)
  intro u hu
  exact Term.same (a.strong u hu) (((sum_eq_sum_iff_of_le hw).mp heq.symm) u hu).ge

end Grid.Isolation

