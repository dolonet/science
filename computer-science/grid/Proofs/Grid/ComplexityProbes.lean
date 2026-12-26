import Grid.ComplexityPatches
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A. Sharp probe bounds

Queries may be adaptive and repeated. The trace lists all probes in order.
A randomized tester is a finite distribution on decision trees. The argument
works over any linearly ordered field, including for non-rational probabilities.
-/
namespace Grid.Complexity.Probes

variable {α : Type}
abbrev Table (α : Type) := α → Bool

inductive Tree (α : Type)
  | leaf (result : Bool)
  | read (key : α) (next : Bool → Tree α)

def answer (t : Table α) : Tree α → Bool
  | .leaf b => b
  | .read i cont => answer t (cont (t i))

def trace (t : Table α) : Tree α → List α
  | .leaf _ => []
  | .read i cont => i :: trace t (cont (t i))

def zeroTable (α : Type) : Table α := fun _ => false

variable [DecidableEq α]

def unitTable (i : α) : Table α := fun j => decide (i = j)

theorem skip (a : Tree α) (i : α) (hi : i ∉ trace (zeroTable α) a) :
    answer (zeroTable α) a = answer (unitTable i) a := by
  induction a with
  | leaf => rfl
  | read j next ih =>
    simp only [trace, List.mem_cons, not_or] at hi
    have e : unitTable i j = zeroTable α j := by simp [unitTable,zeroTable,hi.1]
    simp only [answer,e]
    exact ih _ hi.2

def Sensitive (L : Table α → Bool) : Prop :=
  L (zeroTable α) = false ∧ ∀ i, L (unitTable i) = true

noncomputable def recognizes (n : ℕ) (mode : Mode) : Table (Image n) → Bool := by
  classical
  exact fun t => decide (Search mode (fun x => t x = true))

theorem sensitive_search (n : ℕ) (mode : Mode) :
    Sensitive (recognizes (n+1) mode) := by
  classical
  constructor
  · have h : ¬ Search mode (fun x => zeroTable (Image (n+1)) x = true) := by
      rintro ⟨p,hp⟩
      obtain ⟨x,hx⟩ := p.nonempty
      have hh := (hp x).mpr hx
      contradiction
    simp [recognizes,h]
  · intro x
    have h : Search mode (fun y => unitTable x y = true) :=
      ⟨exactRule mode x,fun y => by simp [exactRule_iff, unitTable, eq_comm]⟩
    simp [recognizes,h]

theorem deterministic (L : Table α → Bool) (hs : Sensitive L)
    (a : Tree α) (exactTest : ∀ t, answer t a = L t) (i : α) :
    i ∈ trace (zeroTable α) a := by
  by_contra hi
  have he := skip a i hi
  rw [exactTest,exactTest,hs.1,hs.2] at he
  contradiction

def scan (L : Table α → Bool) (t : Table α) : List α → Tree α
  | [] => .leaf (L t)
  | i :: is => .read i (fun b => scan L (Function.update t i b) is)

theorem scan_trace (L : Table α → Bool) (x t : Table α) (s : List α) :
    trace x (scan L t s) = s := by
  induction s generalizing t with
  | nil => rfl
  | cons i is ih => simp only [scan,trace,ih]

theorem scan_answer (L : Table α → Bool) (x t : Table α) (s : List α)
    (h : ∀ j, j ∉ s → t j = x j) : answer x (scan L t s) = L x := by
  induction s generalizing t with
  | nil =>
    have : t = x := funext fun j => h j (by simp)
    rw [this]
    rfl
  | cons i is ih =>
    simp only [scan,answer]
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j
      simp [Function.update]
    · simp [Function.update, he, h j (by simp [he,hj])]

variable [Fintype α]

noncomputable def exhaustive (L : Table α → Bool) : Tree α :=
  scan L (zeroTable α) Finset.univ.toList

theorem exhaustive_spec (L : Table α → Bool) (x : Table α) :
    answer x (exhaustive L) = L x ∧ (trace x (exhaustive L)).Nodup ∧
    (trace x (exhaustive L)).length = Fintype.card α := by
  unfold exhaustive
  rw [scan_trace]
  exact ⟨scan_answer _ _ _ _ (by simp),Finset.nodup_toList _, by simp⟩

open Finset
variable {R : Type} [LinearOrderedField R]
variable {Ω : Type} [Fintype Ω]

def error (L : Table α → Bool) (a : Ω → Tree α) (p : Ω → R) (t : Table α) : R :=
  ∑ r, if answer t (a r) = L t then 0 else p r

def expected (a : Ω → Tree α) (p : Ω → R) (t : Table α) : R :=
  ∑ r, p r * ((trace t (a r)).length : R)

theorem randomized_lower (L : Table α → Bool) (hs : Sensitive L)
    (a : Ω → Tree α) (p : Ω → R) (nonneg : ∀ r, 0 ≤ p r)
    (total : ∑ r, p r = 1) (ε : R) (err : ∀ t, error L a p t ≤ ε) :
    (1 - 2*ε) * Fintype.card α ≤ expected a p (zeroTable α) := by
  let z := zeroTable α
  let reads (r : Ω) := (trace z (a r)).toFinset
  let visit (i : α) (r : Ω) := if i ∈ reads r then p r else 0
  have each (i : α) : 1 - 2*ε ≤ ∑ r, visit i r := by
    have hcost : ∑ r, p r ≤ (∑ r, visit i r) + error L a p z + error L a p (unitTable i) := by
      unfold error
      rw [← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum (fun r _ => ?_)
      have hp := nonneg r
      by_cases hi : i ∈ reads r
      · simp only [visit, if_pos hi]
        split <;> split <;> linarith
      · have hn : i ∉ trace z (a r) := by simpa [reads] using hi
        have hskip : answer z (a r) = answer (unitTable i) (a r) := skip _ _ hn
        have he : L z = false := hs.1
        simp only [visit,if_neg hi,zero_add,he,hs.2,← hskip]
        cases answer z (a r) <;> simp
    rw [total] at hcost
    linarith [err z,err (unitTable i)]
  calc
    _ = ∑ _i : α, (1 - 2*ε) := by simp [mul_comm]
    _ ≤ ∑ i, ∑ r, visit i r := sum_le_sum (fun i _ => each i)
    _ = ∑ r, ∑ i, visit i r := sum_comm
    _ ≤ expected a p z := by
      refine sum_le_sum (fun r _ => ?_)
      dsimp only [visit]
      rw [sum_ite_mem]
      simp only [univ_inter, sum_const, nsmul_eq_mul, mul_comm _ (p r)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.toFinset_card_le _)) (nonneg _)

theorem randomized_upper (L : Table α → Bool) (ε : R) (hp : 0 ≤ ε) (hq : 2*ε ≤ 1) :
    ∃ (a : Option Bool → Tree α) (p : Option Bool → R),
       (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
       ∀ t, error L a p t = ε ∧ expected a p t = (1-2*ε) * Fintype.card α := by
  let a : Option Bool → Tree α := fun r => r.elim (exhaustive L) Tree.leaf
  let p : Option Bool → R := fun r => r.elim (1-2*ε) (fun _ => ε)
  refine ⟨a,p,?_,?_,?_⟩
  · rintro (_|_)
    · exact sub_nonneg.mpr hq
    · exact hp
  · simp [p,Fintype.sum_option,Fintype.sum_bool]
  · intro t
    have ht := exhaustive_spec L t
    constructor
    · simp [error,a,p,Fintype.sum_option,Fintype.sum_bool,ht.1,answer]
      cases L t <;> simp
    · simp [expected,a,p,Fintype.sum_option,Fintype.sum_bool,ht.2.2,trace]


/-- Tight worst-case expected number of probes on rows, for each class. -/
theorem sharp (n : ℕ) (mode : Mode) (ε : R) (hp : 0 ≤ ε) (hq : 2*ε ≤ 1) :
    let L := recognizes (n+1) mode
    let B := (1-2*ε) * 2^(n+1)
    (∀ (a : Ω → Tree (Image (n+1))) (p : Ω → R), (∀ r, 0 ≤ p r) →
      (∑ r, p r) = 1 → (∀ t, error L a p t ≤ ε) →
      B ≤ expected a p (zeroTable _)) ∧
    ∃ (a : Option Bool → Tree (Image (n+1))) (p : Option Bool → R),
       (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
       ∀ t, error L a p t = ε ∧ expected a p t = B := by
  dsimp only
  constructor
  · intro a p h1 h2 h3
    simpa [table_card] using randomized_lower _ (sensitive_search n mode) a p h1 h2 ε h3
  · simpa [table_card] using randomized_upper (recognizes (n+1) mode) ε hp hq

end Grid.Complexity.Probes

