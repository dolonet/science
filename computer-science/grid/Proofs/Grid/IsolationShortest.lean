import Grid.IsolationDNF
import Grid.Recovery

/-!
# Appendix B. When is a shortest DNF unique?

Indices are arbitrary. A shortest DNF has one strengthening per placement.
Both colours force equality at each placement. For a one-colour mask the
only obstruction is a pair whose translated masks differ by a single cell
on each side.
-/

namespace Grid.Isolation
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X A B T E : Finset G} {u : G}
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {R : ι → Term G} {j : G → ι}

/-- Quantify over all DNFs with the minimum number of terms.
Corollary 3 identifies that minimum with the number of placements. -/
def UniqueShortest (X A B T : Finset G) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (I : Finset ι) (R : ι → Term G),
    Represents X A B T I R → I.card = T.card → Canonical A B T I R

def Neighbours (D T : Finset G) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, ∃ i : G, shift D v \ shift D u = {i}

theorem Assignment.cover (a : Assignment X A B T I R j) (r : Represents X A B T I R)
    (eq : I.card = T.card) (he : E ∈ table X A B T) :
    ∃ v ∈ T, (R (j v)).holds E := by
  obtain ⟨hs,hm⟩ := mem_table.mp he
  obtain ⟨i,hi,hf⟩ := (r.eval E hs).mp hm
  rw [← a.onto eq] at hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact ⟨v,hv,hf⟩

theorem Assignment.black_exact (a : Assignment X A B T I R j)
    (h : Valid X A B T) (r : Represents X A B T I R) (eq : I.card = T.card)
    (ha : A.Nonempty) (hu : u ∈ T) :
    (R (j u)).pos = shift A u ∧ Disjoint (R (j u)).neg (shift A u) := by
  obtain ⟨v,hv,hm⟩ := a.cover r eq (h.black_mem hu)
  have he : v = u := shiftUnique ha (Term.impl (a.strong v hv) hm).1
  subst v
  exact ⟨Subset.antisymm hm.1 (a.strong u hu).1,hm.2⟩

theorem Assignment.white_exact (a : Assignment X A B T I R j)
    (h : Valid X A B T) (r : Represents X A B T I R) (eq : I.card = T.card)
    (hb : B.Nonempty) (hu : u ∈ T) : (R (j u)).neg = shift B u := by
  obtain ⟨v,hv,hm⟩ := a.cover r eq (h.white_mem hu)
  have le : (R (j v)).neg ⊆ shift B u := by
    intro x hx
    by_contra no
    have hxX := r.onScreen _ (a.toIndex v hv) (mem_union.mpr (.inr hx))
    exact disjoint_left.mp hm.2 hx (mem_sdiff.mpr ⟨hxX,no⟩)
  have he : v = u := shiftUnique hb ((a.strong v hv).2.trans le)
  subst v
  exact Subset.antisymm le (a.strong u hu).2

theorem both_colours (h : Valid X A B T) (ha : A.Nonempty) (hb : B.Nonempty) :
    UniqueShortest X A B T := by
  intro ι _ I R r eq
  obtain ⟨j,a⟩ := assignment h r
  exact ⟨j,a.inj,a.onto eq,fun _ hu => Term.ext (a.black_exact h r eq ha hu).1
    (a.white_exact h r eq hb hu)⟩

theorem black_unique (h : Valid X A ∅ T) (no : ¬ Neighbours A T) :
    UniqueShortest X A ∅ T := by
  intro ι _ I R r eq
  have ha : A.Nonempty := by simpa using h.mask
  obtain ⟨j,a⟩ := assignment h r
  refine ⟨j,a.inj,a.onto eq,?_⟩
  intro u hu
  obtain ⟨hp,hn⟩ := a.black_exact h r eq ha hu
  refine Term.ext hp ?_
  change (R (j u)).neg = shift ∅ u
  rw [empty_shift,eq_empty_iff_forall_not_mem]
  intro i hi
  have hiX := r.onScreen _ (a.toIndex u hu) (mem_union.mpr (.inr hi))
  have hiA := disjoint_left.mp hn hi
  have accepted : insert i (shift A u) ∈ table X A ∅ T := by
    apply mem_table.mpr
    refine ⟨insert_subset hiX (h.black hu),u,hu,subset_insert _ _,?_⟩
    rw [empty_shift]
    exact disjoint_empty_left _
  obtain ⟨v,hv,hm⟩ := a.cover r eq accepted
  have hsub : shift A v ⊆ insert i (shift A u) := (Term.impl (a.strong v hv) hm).1
  have ne : v ≠ u := by
    rintro rfl
    exact disjoint_left.mp hm.2 hi (mem_insert_self _ _)
  have diff : ¬shift A v ⊆ shift A u := fun hs => ne (shiftUnique ha hs)
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr diff
  have keep : ∀ z ∈ shift A v \ shift A u, z = i := by
    intro z hz
    obtain ⟨hzv,hzu⟩ := mem_sdiff.mp hz
    exact (mem_insert.mp (hsub hzv)).resolve_right hzu
  apply no
  refine ⟨u,hu,v,hv,i,Subset.antisymm ?_ ?_⟩
  · exact fun z hz => mem_singleton.mpr (keep z hz)
  · exact singleton_subset_iff.mpr (keep _ hx ▸ hx)

/-- Replace one term by adding a negative literal. The neighbouring placement
accepts precisely the cases that need rescuing. -/
theorem black_alternative (h : Valid X A ∅ T) (pair : Neighbours A T) :
    ¬ UniqueShortest X A ∅ T := by
  obtain ⟨u,hu,v,hv,i,he⟩ := pair
  have hi := mem_sdiff.mp (show i ∈ shift A v \ shift A u by rw [he]; simp)
  have ne : v ≠ u := by rintro rfl; exact hi.2 hi.1
  have hiX := h.black hv hi.1
  let R : G → Term G := fun w => ⟨shift A w, if w = u then {i} else ∅⟩
  have r : Represents X A ∅ T T R := by
    constructor
    · intro w hw z hz
      rcases mem_union.mp hz with hz|hz
      · exact h.black hw hz
      · by_cases eq : w = u
        · have e : z = i := by simpa [R,eq] using hz
          exact e ▸ hiX
        · simp [R,eq] at hz
    · intro E _
      constructor
      · rintro ⟨w,hw,hm⟩
        by_cases eq : w = u
        · subst w
          by_cases ie : i ∈ E
          · refine ⟨v,hv,?_,by simp [R,ne]⟩
            intro z hz
            by_cases hz' : z ∈ shift A u
            · exact hm.1 hz'
            · have he' : z ∈ shift A v \ shift A u := mem_sdiff.mpr ⟨hz,hz'⟩
              rw [he,mem_singleton] at he'
              exact he' ▸ ie
          · exact ⟨u,hu,hm.1,by simp [R,ie]⟩
        · exact ⟨w,hw,hm.1,by simp [R,eq]⟩
      · rintro ⟨w,hw,hm⟩
        exact ⟨w,hw,hm.1,by simp⟩
  intro uniq
  obtain ⟨k,_,onto,exactly⟩ := uniq G T R r rfl
  have hku : u ∈ T.image k := onto.symm ▸ hu
  obtain ⟨w,hw,hw'⟩ := mem_image.mp hku
  have hp := congrArg Term.neg (exactly w hw)
  simp [R,hw',placed] at hp

def Term.dual (s : Term G) : Term G := ⟨s.neg,s.pos⟩

theorem Term.holds_dual {s : Term G} (hs : s.pos ∪ s.neg ⊆ X) :
    s.dual.holds E ↔ s.holds (X \ E) := by
  constructor
  · rintro ⟨hn,hp⟩
    constructor
    · exact fun _ hx => mem_sdiff.mpr
        ⟨hs (mem_union.mpr (.inl hx)),disjoint_left.mp hp hx⟩
    · exact disjoint_left.mpr fun _ hx he => (mem_sdiff.mp he).2 (hn hx)
  · rintro ⟨hp,hn⟩
    constructor
    · intro x hx
      by_contra no
      exact disjoint_left.mp hn hx (mem_sdiff.mpr ⟨hs (mem_union.mpr (.inr hx)),no⟩)
    · exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hp hx)).2

theorem Represents.dual (h : Valid X A B T) (r : Represents X A B T I R) :
    Represents X B A T I (fun i => (R i).dual) := by
  constructor
  · intro i hi
    change (R i).neg ∪ (R i).pos ⊆ X
    rw [union_comm]
    exact r.onScreen i hi
  · intro E _
    have search_dual : Search B A T E ↔ Search A B T (X \ E) := by
      apply exists_congr
      intro v
      apply and_congr_right
      intro hv
      exact Term.holds_dual ((placementDNF h).onScreen v hv)
    rw [search_dual,r.eval _ (sdiff_subset _ _)]
    apply exists_congr
    intro i
    exact and_congr_right fun hi => (Term.holds_dual (r.onScreen i hi)).symm

theorem unique_swap (h : Valid X A B T) (uniq : UniqueShortest X B A T) :
    UniqueShortest X A B T := by
  intro ι _ I R r eq
  obtain ⟨j,hj,honto,he⟩ := uniq ι I _ (Represents.dual h r) eq
  refine ⟨j,hj,honto,?_⟩
  intro v hv
  exact congrArg Term.dual (he v hv)

/-- Appendix B, necessary and sufficient condition for nonuniqueness. -/
theorem nonunique_iff (h : Valid X A B T) :
    ¬ UniqueShortest X A B T ↔ (A = ∅ ∨ B = ∅) ∧ Neighbours (A ∪ B) T := by
  by_cases a : A = ∅
  · subst A
    simp only [true_or,true_and,empty_union,eq_self_iff_true]
    constructor
    · intro hu
      by_contra no
      exact hu (unique_swap h (black_unique h.swap no))
    · exact fun pair uniq => black_alternative h.swap pair (unique_swap h.swap uniq)
  by_cases b : B = ∅
  · subst B
    simp only [or_true,true_and,union_empty,eq_self_iff_true]
    constructor
    · intro hu
      by_contra no
      exact hu (black_unique h no)
    · exact black_alternative h
  exact iff_of_false (not_not.mpr (both_colours h (nonempty_iff_ne_empty.mpr a)
    (nonempty_iff_ne_empty.mpr b))) (fun bad => bad.1.elim a b)

end Grid.Isolation

