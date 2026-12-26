import Grid.ComplexityHardness
import Mathlib.Logic.Equiv.Fin

/-! Explicit conversion of finite clauses to the paper's width-three
representation, with a row of prefixValue flags for each clause. -/

namespace Grid.Complexity.CookTableau
open ThreeSAT

abbrev Lit (α : Type) := α × Bool
abbrev WideCNF (α : Type) := List (List (Lit α))
abbrev Triple (α : Type) := Lit α × Lit α × Lit α

def litTrue (x : α → Bool) (l : Lit α) : Prop := x l.1 = l.2

def wideSatisfies (x : α → Bool) (C : WideCNF α) : Prop :=
  ∀ c ∈ C, ∃ l ∈ c, litTrue x l

def tripleSatisfies (x : α → Bool) (c : Triple α) : Prop :=
  litTrue x c.1 ∨ litTrue x c.2.1 ∨ litTrue x c.2.2

def triplesSatisfy (x : α → Bool) (cs : List (Triple α)) : Prop :=
  ∀ c ∈ cs, tripleSatisfies x c

def unit (l : Lit α) : Triple α := (l,l,l)
def pair (l r : Lit α) : Triple α := (l,r,r)
def opposite (l : Lit α) : Lit α := (l.1,!l.2)
def renameLit (f : α → β) (l : Lit α) : Lit β := (f l.1,l.2)

def renameTriple (f : α → β) (c : Triple α) : Triple β :=
  (renameLit f c.1,renameLit f c.2.1,renameLit f c.2.2)

@[simp] theorem triple_rename (x : β → Bool) (f : α → β) (c : Triple α) :
    tripleSatisfies x (renameTriple f c) ↔ tripleSatisfies (x ∘ f) c := Iff.rfl

private theorem unit_ok (x : α → Bool) (l : Lit α) :
    tripleSatisfies x (unit l) ↔ litTrue x l := by simp [tripleSatisfies,unit]

private def gate (a : Lit α) (p q : α) : List (Triple α) :=
  [pair (opposite a) (q,true),pair (p,false) (q,true),(a,(p,true),(q,false))]

@[simp] private theorem triples_cons (x : α → Bool) (c : Triple α) (cs : List (Triple α)) :
    triplesSatisfy x (c :: cs) ↔ tripleSatisfies x c ∧ triplesSatisfy x cs := by
  constructor
  · intro h
    exact ⟨h _ (List.mem_cons_self _ _),fun a ha => h _ (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨h,hh⟩ a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h
    · exact hh _ ha

@[simp] private theorem triples_nil (x : α → Bool) : triplesSatisfy x [] := by
  intro _ h
  cases h

private theorem gate_ok (x : α → Bool) (a : Lit α) (p q : α) :
    triplesSatisfy x (gate a p q) ↔ x q = (x p || (x a.1 == a.2)) := by
  rcases a with ⟨a,b⟩
  simp only [gate,triples_cons,triples_nil,and_true,tripleSatisfies,pair,opposite,litTrue]
  cases hp : x p <;> cases hq : x q <;> cases ha : x a <;> cases b <;>
    simp [hp,hq,ha]

private def prefixValue (x : α → Bool) (c : List (Lit α)) : ℕ → Bool
  | 0 => false
  | j+1 => prefixValue x c j || ((c.get? j).map (fun l => (x l.1 == l.2))).getD false

private theorem prefix_true (x : α → Bool) (c : List (Lit α)) {k : ℕ} (hk : k ≤ c.length) :
    prefixValue x c k = true ↔ ∃ j : Fin c.length, j.val < k ∧ litTrue x (c.get j) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have hlt : k < c.length := hk
    rw [prefixValue,List.get?_eq_get hlt]
    change (prefixValue x c k || (x (c.get ⟨k,hlt⟩).1 == (c.get ⟨k,hlt⟩).2)) = true ↔ _
    simp only [Bool.or_eq_true,ih hlt.le,beq_iff_eq,litTrue]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨⟨k,hlt⟩,Nat.lt_succ_self _,h⟩
    · rintro ⟨j,hj,h⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh | hh
      · exact Or.inl ⟨j,hh,h⟩
      · have he : j = (⟨k,hlt⟩ : Fin c.length) := Fin.ext hh
        exact Or.inr (he ▸ h)

abbrev Aux (C : WideCNF α) (W : ℕ) := Fin C.length × Fin (W+1)

def getClause (C : WideCNF α) (j : Fin C.length) := C.get j

def slot (C : WideCNF α) (W : ℕ) (j : Fin C.length) {k : ℕ} (hk : k ≤ W) :
    α ⊕ Aux C W := .inr (j,⟨k,by omega⟩)

def expandClause (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (hj : (getClause C j).length ≤ W) : List (Triple (α ⊕ Aux C W)) :=
  [unit (slot C W j (k:=0) (Nat.zero_le _),false),
    unit (slot C W j hj,true)] ++
    (List.finRange (getClause C j).length).bind (fun i =>
      gate (renameLit Sum.inl ((getClause C j).get i))
        (slot C W j (k:=i.val) (by omega))
        (slot C W j (k:=i.val+1) (by omega)))

private theorem triples_append (x : α → Bool) (C D : List (Triple α)) :
    triplesSatisfy x (C ++ D) ↔ triplesSatisfy x C ∧ triplesSatisfy x D := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h,k⟩ c hc
    exact (List.mem_append.mp hc).elim (h c) (k c)

private theorem triples_bind (x : β → Bool) (L : List α) (f : α → List (Triple β)) :
    triplesSatisfy x (L.bind f) ↔ ∀ a ∈ L, triplesSatisfy x (f a) := by
  constructor
  · intro h a ha c hc
    exact h c (List.mem_bind.mpr ⟨a,ha,hc⟩)
  · intro h c hc
    obtain ⟨a,ha,hc⟩ := List.mem_bind.mp hc
    exact h a ha c hc

private theorem satisfies_expandClause (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (hj : (getClause C j).length ≤ W) (x : α ⊕ Aux C W → Bool) :
    triplesSatisfy x (expandClause C W j hj) ↔
      x (slot C W j (k:=0) (Nat.zero_le _)) = false ∧
      x (slot C W j hj) = true ∧
      ∀ i : Fin (getClause C j).length,
        x (slot C W j (k:=i.val+1) (by omega)) =
          (x (slot C W j (k:=i.val) (by omega)) ||
            ((x ∘ Sum.inl) ((getClause C j).get i).1 == ((getClause C j).get i).2)) := by
  simp only [expandClause,triples_append,triples_cons,triples_nil,and_true,unit_ok,triples_bind]
  constructor
  · rintro ⟨⟨h0,h1⟩,h⟩
    exact ⟨h0,h1,fun i => (gate_ok _ _ _ _).mp (h i (List.mem_finRange _))⟩
  · rintro ⟨h0,h1,h⟩
    exact ⟨⟨h0,h1⟩,fun i _ => (gate_ok _ _ _ _).mpr (h i)⟩

private theorem expandClause_sound (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (hj : (getClause C j).length ≤ W) {x : α ⊕ Aux C W → Bool}
    (h : triplesSatisfy x (expandClause C W j hj)) :
    ∃ l ∈ getClause C j, litTrue (x ∘ Sum.inl) l := by
  obtain ⟨h0,h1,hs⟩ := (satisfies_expandClause C W j hj x).mp h
  have he (k : ℕ) (hk : k ≤ (getClause C j).length) :
      x (slot C W j (hk.trans hj)) = prefixValue (x ∘ Sum.inl) (getClause C j) k := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hlt : k < (getClause C j).length := hk
      rw [hs ⟨k,hlt⟩,ih hlt.le,prefixValue,List.get?_eq_get hlt]
      rfl
  have hh := he (getClause C j).length le_rfl
  rw [h1] at hh
  obtain ⟨i,_,hi⟩ := (prefix_true _ _ le_rfl).mp hh.symm
  exact ⟨_,List.get_mem _ _ i.isLt,hi⟩

private def extend (x : α → Bool) (C : WideCNF α) (W : ℕ) : α ⊕ Aux C W → Bool
  | .inl a => x a
  | .inr p => prefixValue x (getClause C p.1) p.2.val

private theorem expandClause_complete (C : WideCNF α) (W : ℕ) (j : Fin C.length)
    (hj : (getClause C j).length ≤ W) {x : α → Bool}
    (h : ∃ l ∈ getClause C j, litTrue x l) :
    triplesSatisfy (extend x C W) (expandClause C W j hj) := by
  apply (satisfies_expandClause C W j hj _).mpr
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨l,hl,hh⟩ := h
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hl
    exact (prefix_true _ _ le_rfl).mpr ⟨k,k.isLt,hk.symm ▸ hh⟩
  · intro j'
    change prefixValue x (getClause C j) (j'.val+1) =
      (prefixValue x (getClause C j) j'.val || (x ((getClause C j).get j').1 == ((getClause C j).get j').2))
    rw [prefixValue,List.get?_eq_get j'.isLt]
    rfl

def expand (C : WideCNF α) (W : ℕ) (h : ∀ j, (getClause C j).length ≤ W) :
    List (Triple (α ⊕ Aux C W)) :=
  (List.finRange C.length).bind (fun j => expandClause C W j (h j))

theorem expand_iff (C : WideCNF α) (W : ℕ) (h : ∀ j, (getClause C j).length ≤ W) :
    (∃ x, triplesSatisfy x (expand C W h)) ↔ ∃ x, wideSatisfies x C := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ Sum.inl,fun c hc => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact expandClause_sound C W j (h j) (fun d hd =>
      hx d (List.mem_bind.mpr ⟨j,List.mem_finRange _,hd⟩))
  · rintro ⟨x,hx⟩
    refine ⟨extend x C W,fun c hc => ?_⟩
    obtain ⟨j,_,hj⟩ := List.mem_bind.mp hc
    exact expandClause_complete C W j (h j)
      (hx _ (List.get_mem _ _ j.isLt)) c hj

theorem bind_length_le {f : α → List β} (xs : List α) {K : ℕ}
    (h : ∀ x ∈ xs, (f x).length ≤ K) : (xs.bind f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self _ _)
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (f x ++ xs.bind f).length ≤ (xs.length+1)*K
    rw [List.length_append,Nat.add_mul,one_mul]
    exact (Nat.add_le_add hx hh).trans_eq (Nat.add_comm _ _)

theorem expand_length (C : WideCNF α) (W : ℕ) (h : ∀ j, (getClause C j).length ≤ W) :
    (expand C W h).length ≤ C.length*(3*W+2) := by
  unfold expand
  refine (bind_length_le (List.finRange C.length) (K:=3*W+2) ?_).trans_eq
    (by rw [List.length_finRange])
  intro j _
  unfold expandClause
  rw [List.length_append]
  have hh : ((List.finRange (getClause C j).length).bind (fun i =>
      gate (renameLit Sum.inl ((getClause C j).get i))
        (slot C W j (k:=i.val) (by have := h j; omega))
        (slot C W j (k:=i.val+1) (by have := h j; omega)))).length ≤
        (List.finRange (getClause C j).length).length*3 :=
    bind_length_le _ (fun _ _ => le_rfl)
  rw [List.length_finRange] at hh
  have hj := h j
  simp only [List.length_cons,List.length_nil] at *
  omega

def number (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ) :
    α ⊕ Aux C W ≃ Fin (n+C.length*(W+1)) :=
  (e.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- All addresses are computed from finite product and sum indices. -/
def toThreeSAT (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ) (h : ∀ j, (getClause C j).length ≤ W) :
    Formula (n+C.length*(W+1)) (expand C W h).length :=
  fun i => renameTriple (number e C W) ((expand C W h).get i)

theorem toThreeSAT_iff (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    Sat (toThreeSAT e C W h) ↔ ∃ x, wideSatisfies x C := by
  rw [← expand_iff C W h]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ number e C W,fun c hc => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact hx j
  · rintro ⟨x,hx⟩
    refine ⟨x ∘ (number e C W).symm,fun j => ?_⟩
    have hh := hx _ (List.get_mem _ _ j.isLt)
    change tripleSatisfies (x ∘ (number e C W).symm)
      (renameTriple (number e C W) ((expand C W h).get j))
    rw [triple_rename]
    simpa [Function.comp_def] using hh

end Grid.Complexity.CookTableau
