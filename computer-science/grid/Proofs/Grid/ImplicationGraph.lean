import Grid.ComplexityTests

/-! A logarithmic-space test for unsatisfiability of the width-two
instances. Variables outside the active window are fixed to false. -/
namespace Grid.Implication
open Finset Succinct Succinct.Solver
open Isolation (Term)
variable {G : Type} [DecidableEq G] {X E : Finset G} {D : Finset (Term G)}

abbrev Lit (G : Type) := G × Bool
def flip (u : Lit G) : Lit G := (u.1,!u.2)

@[simp] theorem flip_flip (u : Lit G) : flip (flip u) = u := by simp [flip]
@[simp] theorem flip_fst (u : Lit G) : (flip u).1 = u.1 := rfl
@[simp] theorem flip_ne (u : Lit G) : flip u ≠ u := by
  rcases u with ⟨i,b⟩
  cases b <;> simp [flip]

def active (X : Finset G) (t : Term G) := (letters t).filter fun l => l.1 ∈ X

def forbidden (X : Finset G) (D : Finset (Term G)) (P : Lit G → Prop) :=
  ∃ t ∈ D, t.pos ⊆ X ∧ ∀ l ∈ active X t, P l

def edge (X : Finset G) (D : Finset (Term G)) (u v : Lit G) :=
  u.1 ∈ X ∧ v.1 ∈ X ∧ forbidden X D (fun l => l = u ∨ l = flip v)

def value (E : Finset G) (l : Lit G) := (l.1 ∈ E ↔ l.2 = true)

@[simp] theorem value_flip (E : Finset G) (l : Lit G) :
    value E (flip l) ↔ ¬ value E l := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [value,flip]

theorem active_iff (he : E ⊆ X) (t : Term G) :
    t.holds E ↔ t.pos ⊆ X ∧ ∀ l ∈ active X t, value E l := by
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp.trans he,?_⟩
    rintro ⟨i,b⟩ h
    cases b <;> simp [active,letters] at h <;> simp [value]
    · exact disjoint_left.mp hn h.1
    · exact hp h.1
  · rintro ⟨hp,h⟩
    constructor
    · intro i hi
      exact (h (i,true) (by simp [active,letters,hi,hp hi])).mpr rfl
    · apply disjoint_left.mpr
      intro i hn hi
      exact Bool.false_ne_true ((h (i,false) (by simp [active,letters,hn,he hi])).mp hi)

theorem edge.reverse {u v : Lit G} (h : edge X D u v) : edge X D (flip v) (flip u) := by
  obtain ⟨hu,hv,t,ht,hp,ha⟩ := h
  exact ⟨hv,hu,t,ht,hp,fun l hl => by simpa [or_comm] using ha l hl⟩

abbrev Reach (X : Finset G) (D : Finset (Term G)) := Relation.ReflTransGen (edge X D)

theorem reverse_path {u v : Lit G} (h : Reach X D u v) : Reach X D (flip v) (flip u) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.reverse ih

def closed (X : Finset G) (D : Finset (Term G)) (P : Lit G → Prop) :=
  ∀ u v, P u → Reach X D u v → P v

def consistent (P : Lit G → Prop) := ∀ u, P u → ¬P (flip u)

def conflict (X : Finset G) (D : Finset (Term G)) :=
  ∃ u : Lit G, u.1 ∈ X ∧ Reach X D u (flip u) ∧ Reach X D (flip u) u


theorem extend_closed {P : Lit G → Prop} (hp : closed X D P) (hc : consistent P)
    {u : Lit G} (ha : ¬P (flip u)) (hb : ¬Reach X D u (flip u)) :
    let Q := fun v => P v ∨ Reach X D u v
    closed X D Q ∧ consistent Q := by
  constructor
  · intro a b h k
    exact h.imp (fun h => hp a b h k) (fun h => h.trans k)
  · rintro a (h|h) (k|k)
    · exact hc _ h k
    · exact ha (hp _ _ h (by simpa using reverse_path k))
    · exact ha (hp _ _ k (reverse_path h))
    · exact hb (k.trans (by simpa using reverse_path h))

theorem completion (hn : ¬ conflict X D) (Y : Finset G) (hy : Y ⊆ X) :
    ∃ P, closed X D P ∧ consistent P ∧ ∀ i ∈ Y, P (i,true) ∨ P (i,false) := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨fun _ => False,fun _ _ h => h.elim,fun _ h => h.elim,by simp⟩
  | @insert i Y _ ih =>
    obtain ⟨hi,hy⟩ := insert_subset_iff.mp hy
    obtain ⟨P,hp,hc,hd⟩ := ih hy
    by_cases h : P (i,true) ∨ P (i,false)
    · exact ⟨P,hp,hc,(forall_mem_insert _ _ _).mpr ⟨h,hd⟩⟩
    obtain ⟨ht,hf⟩ := not_or.mp h
    by_cases e : Reach X D (i,true) (i,false)
    · have h' : ¬Reach X D (i,false) (i,true) :=
        fun q => hn ⟨(i,true),hi,e,q⟩
      obtain ⟨hm,hk⟩ := extend_closed hp hc (u := (i,false)) ht h'
      refine ⟨_,hm,hk,(forall_mem_insert _ _ _).mpr ⟨Or.inr (Or.inr .refl),?_⟩⟩
      exact fun j hj => (hd j hj).imp Or.inl Or.inl
    · obtain ⟨hm,hk⟩ := extend_closed hp hc (u := (i,true)) hf e
      refine ⟨_,hm,hk,(forall_mem_insert _ _ _).mpr ⟨Or.inl (Or.inr .refl),?_⟩⟩
      exact fun j hj => (hd j hj).imp Or.inl Or.inl

theorem model_closed (he : E ⊆ X) (h : ∀ t ∈ D, ¬t.holds E) :
    closed X D (value E) := by
  intro u v hv hr
  induction hr with
  | refl => exact hv
  | @tail a b _ hab ih =>
    by_contra hb
    obtain ⟨_,_,t,ht,hp,ha⟩ := hab
    refine h t ht ((active_iff he t).mpr ⟨hp,?_⟩)
    intro l hl
    rcases ha l hl with rfl|rfl
    · exact ih
    · exact (value_flip ..).mpr hb


theorem pair_cover {L : Finset (Lit G)} (h : L.Nonempty) (hc : L.card ≤ 2) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ l ∈ L, l = a ∨ l = b := by
  obtain ⟨a,ha⟩ := h
  have he := card_erase_add_one ha
  by_cases h : (L.erase a).Nonempty
  · obtain ⟨b,hb⟩ := h
    refine ⟨a,ha,b,(mem_erase.mp hb).2,?_⟩
    intro l hl
    by_cases hn : l = a
    · exact Or.inl hn
    · exact Or.inr (card_le_one.mp (by omega : (L.erase a).card ≤ 1) _ (mem_erase.mpr ⟨hn,hl⟩) _ hb)
  · refine ⟨a,ha,a,ha,?_⟩
    exact fun l hl => Or.inl (by_contra fun hn => h ⟨l,mem_erase.mpr ⟨hn,hl⟩⟩)

def emptyClause (X : Finset G) (D : Finset (Term G)) :=
  ∃ t ∈ D, t.pos ⊆ X ∧ active X t = ∅

theorem unsat_iff (hw : AtMost D 2) :
    ¬ SatCNF X D ↔ emptyClause X D ∨ conflict X D := by
  classical
  constructor
  · intro hn
    by_contra hb
    obtain ⟨hem,hco⟩ := not_or.mp hb
    obtain ⟨P,hp,hc,hd⟩ := completion hco X Subset.rfl
    let E := X.filter fun i => P (i,true)
    have he : E ⊆ X := filter_subset ..
    have H (l : Lit G) (hl : l.1 ∈ X) (hv : value E l) : P l := by
      rcases l with ⟨i,b⟩
      cases b
      · rcases hd i hl with h|h
        · exact (Bool.false_ne_true (hv.mp (mem_filter.mpr ⟨hl,h⟩))).elim
        · exact h
      · exact (mem_filter.mp (hv.mpr rfl)).2
    refine hn ⟨E,he,?_⟩
    intro t ht hv
    obtain ⟨htx,hl⟩ := (active_iff he t).mp hv
    have ha := nonempty_iff_ne_empty.mpr (show active X t ≠ ∅ from fun e => hem ⟨_,ht,htx,e⟩)
    obtain ⟨a,h₁,b,h₂,hh⟩ := pair_cover ha
      ((card_filter_le ..).trans ((letters_card _).trans (hw _ ht)))
    have ax := (mem_filter.mp h₁).2
    have bx := (mem_filter.mp h₂).2
    have e : edge X D a (flip b) :=
      ⟨ax,bx,t,ht,htx,by simpa using hh⟩
    exact hc b (H _ bx (hl _ h₂)) (hp a _ (H _ ax (hl _ h₁)) (.single e))
  · rintro (⟨t,ht,htx,h⟩|⟨l,_,hl,hr⟩) ⟨E,he,hv⟩
    · exact hv t ht ((active_iff he t).mpr ⟨htx,by simp [h]⟩)
    · have hp := model_closed he hv
      by_cases h : value E l
      · exact (value_flip ..).mp (hp _ _ h hl) h
      · exact h (hp _ _ ((value_flip ..).mpr h) hr)

end Grid.Implication
