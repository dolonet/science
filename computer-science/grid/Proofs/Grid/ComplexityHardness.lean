import Grid.ComplexityClasses
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Section 7.2. Theorem 16, reduction from unsatisfiability of 3-CNF

The input has m variables and k clauses. Each literal is a cell and its
satisfying bit. Repeating literals permits clauses of length one or two.
The output DNF is represented by listing the falsifying triples of the new
clauses. The row is z, w, the old variables, one fresh bit per clause, u.
-/

namespace Grid.Complexity.ThreeSAT

variable {m k n : ℕ}

abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Literal n × Literal n × Literal n
abbrev Formula (m k : ℕ) := Fin k → Clause m

def sat (x : Image n) (l : Literal n) := x l.1 = l.2

def satisfies (x : Image n) (c : Clause n) : Prop :=
  sat x c.1 ∨ sat x c.2.1 ∨ sat x c.2.2

def Sat (F : Formula m k) := ∃ x, ∀ j, satisfies x (F j)

abbrev N (m k : ℕ) := m + k + 3
def z (m k : ℕ) : Fin (N m k) := ⟨0,by unfold N; omega⟩
def w (m k : ℕ) : Fin (N m k) := ⟨1,by unfold N; omega⟩
def u (m k : ℕ) : Fin (N m k) := ⟨m+k+2,by unfold N; omega⟩

def old (k : ℕ) (i : Fin m) : Fin (N m k) := ⟨i.val+2,by unfold N; omega⟩
def aux (m : ℕ) (j : Fin k) : Fin (N m k) := ⟨m+j.val+2,by unfold N; omega⟩
def liftLit (k : ℕ) (l : Literal m) : Literal (N m k) := (old k l.1,l.2)

abbrev Ix (m k : ℕ) := Fin (m+k+2) ⊕ Bool ⊕ (Fin k × Bool)

theorem term_count (m k : ℕ) : Fintype.card (Ix m k) = m + 3*k + 4 := by
  simp [Ix,Fintype.card_sum,Fintype.card_prod]
  omega

def clauses (F : Formula m k) : Ix m k → Clause (N m k)
  | .inl i => ((z m k,true), (i.succ,false), (i.succ,false))
  | .inr (.inl false) => ((z m k,false), (w m k,true), (w m k,true))
  | .inr (.inl true) => ((z m k,false), (u m k,false), (u m k,false))
  | .inr (.inr (j,false)) => ((z m k,false), liftLit k (F j).1, (aux m j,true))
  | .inr (.inr (j,true)) => ((aux m j,false), liftLit k (F j).2.1, liftLit k (F j).2.2)

def reject (F : Formula m k) (v : Image (N m k)) : Prop :=
  ∀ i, satisfies v (clauses F i)

def target (F : Formula m k) : FunctionOn (N m k) :=
  fun v => ∃ i, v (clauses F i).1.1 ≠ (clauses F i).1.2 ∧
    v (clauses F i).2.1.1 ≠ (clauses F i).2.1.2 ∧
    v (clauses F i).2.2.1 ≠ (clauses F i).2.2.2

theorem target_iff (F : Formula m k) (v : Image (N m k)) :
    target F v ↔ ¬ reject F v := by
  simp only [target,reject,satisfies,sat,not_forall,not_or,ne_eq]

theorem reject_blank (F : Formula m k) : reject F (blank _) := by
  rintro (_ | (b | ⟨j,b⟩))
  · simp [clauses,satisfies,sat,blank]
  · cases b <;> simp [clauses,satisfies,sat,blank]
  · cases b <;> simp [clauses,satisfies,sat,blank]

theorem reject_z_zero {F : Formula m k} {v : Image (N m k)}
    (h : reject F v) (hz : v (z m k) = false) : v = blank _ := by
  funext i
  refine Fin.cases hz (fun j => ?_) i
  simpa [clauses,satisfies,sat,hz,blank] using h (.inl j)

theorem reject_z_one {F : Formula m k} {v : Image (N m k)}
    (h : reject F v) (hz : v (z m k) = true) :
    v (w m k) = true ∧ v (u m k) = false ∧ Sat F := by
  refine ⟨?_,?_,fun i => v (old k i),?_⟩
  · simpa [clauses,satisfies,sat,hz] using h (.inr (.inl false))
  · simpa [clauses,satisfies,sat,hz] using h (.inr (.inl true))
  · intro j
    have h₁ := h (.inr (.inr (j,false)))
    have h₂ := h (.inr (.inr (j,true)))
    cases hv : v (aux m j) with
    | false =>
      left
      simpa [clauses,satisfies,sat,hz,hv,liftLit] using h₁
    | true =>
      right
      simpa [clauses,satisfies,sat,hv,liftLit] using h₂

def word (x : Image m) (y : Image k) : Image (N m k) := fun i =>
  if i.val < 2 then true
  else if h : i.val-2 < m then x ⟨i.val-2,h⟩
  else if h : i.val-(m+2) < k then y ⟨i.val-(m+2),h⟩ else false

@[simp] theorem word_z (x : Image m) (y : Image k) : word x y (z m k) = true := by
  simp [word,z]

@[simp] theorem word_w (x : Image m) (y : Image k) : word x y (w m k) = true := by
  simp [word,w]

@[simp] theorem word_u (x : Image m) (y : Image k) : word x y (u m k) = false := by
  simp [word,u]

@[simp] theorem word_old (x : Image m) (y : Image k) (i : Fin m) :
    word x y (old k i) = x i := by
  simp [word,old,i.isLt]

@[simp] theorem word_aux (x : Image m) (y : Image k) (j : Fin k) :
    word x y (aux m j) = y j := by
  simp [word,aux,show ¬m + j.val + 2 < 2 from by omega,show ¬m + j.val < m from by omega]

theorem sat_reject {F : Formula m k} (h : Sat F) :
    ∃ v, reject F v ∧ v (z m k) = true := by
  obtain ⟨x,hx⟩ := h
  let y : Image k := fun j => decide (x (F j).1.1 ≠ (F j).1.2)
  refine ⟨word x y,?_,word_z _ _⟩
  rintro (i | (b | ⟨j,b⟩))
  · simp [clauses,satisfies,sat]
  · cases b <;> simp [clauses,satisfies,sat]
  · cases b with
    | false =>
      by_cases h : x (F j).1.1 = (F j).1.2 <;> simp [clauses,satisfies,sat,liftLit,y,h]
    | true =>
      have hh := hx j
      simpa [clauses,satisfies,sat,liftLit,y] using hh

theorem target_unsat {F : Formula m k} (h : ¬Sat F) :
    ∀ x, target F x ↔ black x := by
  intro x
  rw [target_iff]
  constructor
  · intro hx
    by_contra hn
    rw [not_black_iff] at hn
    exact hx (hn.symm ▸ reject_blank F)
  · intro hx hr
    cases hz : x (z m k) with
    | false => exact ((not_black_iff _).mpr (reject_z_zero hr hz)) hx
    | true => exact h (reject_z_one hr hz).2.2

theorem target_spike (F : Formula m k) (i : Fin (N m k)) : target F (spike i) := by
  rw [target_iff]
  intro hr
  cases hz : spike i (z m k) with
  | false =>
    have hh := congrFun (reject_z_zero hr hz) i
    simp [blank, spike] at hh
  | true =>
    have hw := (reject_z_one hr hz).1
    simp [spike] at hw hz
    have ht := hz.symm.trans hw
    have := congrArg Fin.val ht
    simp [z,w] at this

theorem target_full (F : Formula m k) : target F (solid _) := by
  rw [target_iff]
  intro hr
  have hh := (reject_z_one hr rfl).2.1
  contradiction

theorem search_iff_unsat (mode : Mode) (F : Formula m k) :
    Search mode (target F) ↔ ¬ Sat F := by
  constructor
  · intro h hs
    have hblank : ¬target F (blank _) := by
      rw [target_iff]
      exact fun he => he (reject_blank F)
    have hrig := search_rigid mode h hblank (target_spike F) (target_full F)
    obtain ⟨v,hv,hz⟩ := sat_reject hs
    exact (target_iff F v).mp ((hrig v).mpr ⟨_,hz⟩) hv
  · exact fun h => search_black (by unfold N; omega) mode (target_unsat h)

def slide (x : Image (n+1)) : Image (n+1) :=
  Fin.cases false (fun j => x j.castSucc)

theorem slide_trans {x : Image (n+1)} (hl : x (Fin.last n) = false) :
    Trans x (slide x) := by
  refine ⟨1,0,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · simp [hl]
    · exact ⟨j.succ,by simpa [slide] using hj,rfl⟩
  · intro j
    refine Fin.cases ?_ (fun i hi => ?_) j
    · simp [slide]
    · exact ⟨i.castSucc,by simpa [slide] using hi,rfl⟩

theorem figureDict_iff_unsat (F : Formula m k) :
    FigureDict (target F) ↔ ¬ Sat F := by
  constructor
  · intro h hs
    obtain ⟨v,hv,hz⟩ := sat_reject hs
    have hu := (reject_z_one hv hz).2.1
    have ht : Trans v (slide v) := slide_trans hu
    have hsli : target F (slide v) := by
      rw [target_iff]
      intro hr
      have hh := reject_z_zero hr (by change slide v 0 = false; simp [slide])
      have hb : black (slide v) := black_of_trans ht ⟨_,hz⟩
      exact ((not_black_iff _).mpr hh) hb
    exact (target_iff F v).mp (((figureDict_iff _).mp h).2 _ _ ht.symm hsli) hv
  · exact fun h => figureDict_black (target_unsat h)

end Grid.Complexity.ThreeSAT

