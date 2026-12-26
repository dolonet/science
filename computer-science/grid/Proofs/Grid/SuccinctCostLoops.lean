import Grid.SuccinctCostWitness

/-!
# Bounded scans over explicitly listed data

A test carries a Boolean result and the operation count of a full
evaluation, including failed comparisons and scans after an early hit.
The result is related to the indicated proposition. The last field
certifies a bound by a fixed power of B+4. The constructors below use
only Boolean gates, arithmetic on coordinates and scans. Every finite
quantifier is justified by recursion on any explicit enumeration.
-/

namespace Grid.SuccinctCost
open Finset

structure Test (B d : ℕ) (P : Prop) where
  value : Bool
  steps : ℕ
  correct : value = true ↔ P
  bound : steps ≤ (B+4)^d

namespace Test
variable {B d e : ℕ} {P Q : Prop} {α : Type}

def same (t : Test B d P) (h : P ↔ Q) : Test B d Q :=
  ⟨t.value,t.steps,t.correct.trans h,t.bound⟩

def up (t : Test B d P) (h : d ≤ e) : Test B e P :=
  ⟨t.value,t.steps,t.correct,t.bound.trans (Nat.pow_le_pow_right (by omega) h)⟩

def yes (B : ℕ) : Test B 0 True := ⟨true,1,by simp,le_rfl⟩

theorem pair_bound (a : Test B d P) (b : Test B e Q) :
    a.steps+b.steps+1 ≤ (B+4)^(max d e+1) := by
  let M := (B+4)^(max d e)
  have ha : a.steps ≤ M := (a.up (le_max_left d e)).bound
  have hb : b.steps ≤ M := (b.up (le_max_right d e)).bound
  have hm : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left M (by omega : 3 ≤ B+4))
  omega

def both (a : Test B d P) (b : Test B e Q) : Test B (max d e+1) (P ∧ Q) :=
  ⟨a.value && b.value,a.steps+b.steps+1,by simp [a.correct,b.correct],pair_bound a b⟩

def either (a : Test B d P) (b : Test B e Q) : Test B (max d e+1) (P ∨ Q) :=
  ⟨a.value || b.value,a.steps+b.steps+1,by simp [a.correct,b.correct],pair_bound a b⟩

def flip (a : Test B d P) : Test B (d+1) (¬P) := by
  refine ⟨!a.value,a.steps+1,by simp [← a.correct],?_⟩
  have he := pair_bound a (yes B)
  rw [max_eq_left (Nat.zero_le _)] at he
  omega

def imp (a : Test B d P) (b : Test B e Q) : Test B (max (d+1) e+1) (P → Q) :=
  (a.flip.either b).same (by tauto)

def agrees (a : Test B d P) (b : Test B e Q) :
    Test B (max (max (d+1) e+1) (max (e+1) d+1)+1) (P ↔ Q) :=
  ((a.imp b).both (b.imp a)).same (by tauto)

/-- A loop visits every record and combines the result in one step. -/
def scan (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true,1)
  | x::l =>
    let a := f x
    let b := scan f l
    (a.1 && b.1,a.2+b.2+1)

theorem scan_spec (f : α → Bool × ℕ) (l : List α) :
    (scan f l).1 = true ↔ ∀ x ∈ l, (f x).1 = true := by
  induction l with
  | nil => simp [scan]
  | cons x l ih => simp [scan,ih]

theorem scan_steps (f : α → Bool × ℕ) (l : List α) {k : ℕ}
    (h : ∀ x, (f x).2 ≤ k) :
    (scan f l).2 ≤ l.length * (k+1) + 1 := by
  induction l with
  | nil => simp [scan]
  | cons x l ih =>
    simp only [scan,List.length_cons,Nat.succ_mul]
    have := h x
    omega

def allList {P : α → Prop} (l : List α) (hl : l.length ≤ B)
    (covers : ∀ x, x ∈ l) (f : ∀ x, Test B d (P x)) :
    Test B (d+2) (∀ x, P x) := by
  let g := fun x => ((f x).value,(f x).steps)
  refine ⟨(scan g l).1,(scan g l).2,?_,?_⟩
  · rw [scan_spec]
    exact ⟨fun h x => (f x).correct.mp (h x (covers x)),
      fun h x _ => (f x).correct.mpr (h x)⟩
  · have hm : 1 ≤ (B+4)^d := Nat.one_le_pow _ _ (by omega)
    have hb := scan_steps g l (k:=(B+4)^d) (fun x => (f x).bound)
    have hi := Nat.mul_le_mul hl (show (B+4)^d+1 ≤ (B+4)^(d+1) by
      rw [pow_succ]; nlinarith)
    have hp : 1 ≤ (B+4)^(d+1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ,mul_comm,add_mul]
    omega

noncomputable def all [Fintype α] {P : α → Prop} (h : Fintype.card α ≤ B)
    (f : ∀ x, Test B d (P x)) : Test B (d+2) (∀ x, P x) :=
  allList (univ : Finset α).toList (by simpa using h) (by simp) f


noncomputable def every (s : Finset α) (h : s.card ≤ B) {P : α → Prop}
    (f : ∀ x ∈ s, Test B d (P x)) : Test B (d+2) (∀ x ∈ s, P x) :=
  (all (α:=↥s) (by simpa using h) (P:=fun x => P x.val) (fun x => f x.val x.property)).same
    ⟨fun a x hx => a ⟨x,hx⟩,fun a x => a x.val x.property⟩

noncomputable def someIn (s : Finset α) (h : s.card ≤ B) {P : α → Prop}
    (f : ∀ x ∈ s, Test B d (P x)) : Test B (d+4) (∃ x ∈ s, P x) :=
  ((every s h (P:=fun x => ¬P x) (fun x hx => (f x hx).flip)).flip).same
    (by push_neg; rfl)

noncomputable def some [Fintype α] {P : α → Prop} (h : Fintype.card α ≤ B)
    (f : ∀ x, Test B d (P x)) : Test B (d+4) (∃ x, P x) :=
  (all h (P:=fun x => ¬P x) (fun x => (f x).flip)).flip.same (by push_neg; rfl)

end Test
end Grid.SuccinctCost

