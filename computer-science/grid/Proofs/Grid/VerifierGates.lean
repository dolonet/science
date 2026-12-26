import Grid.ComplexityCertificate
import Grid.ComplexityTableCopy

/-!
# Section 7.3. A finite Boolean formula model for dictionary verification

The shape of the screen and input lengths determine the wiring. Every
constant, bit read and fan-in two Boolean operation costs one. A quantified
test expands into a chain of binary gates, including the initial constant.
There are no primitive set operations or uncharged calls to predicates on
the data. The cost is formula size, without sharing.
-/
namespace Grid.Verifier

inductive Gate (I : Type) : ℕ → Type
  | bit (i : I) : Gate I 1
  | lit (b : Bool) : Gate I 1
  | op {a b} (g : Bool → Bool → Bool) (x : Gate I a) (y : Gate I b) : Gate I (a+b+1)

namespace Gate
variable {I J : Type} {a b : ℕ}

def eval (x : I → Bool) : {n : ℕ} → Gate I n → Bool
  | _, .bit i => x i
  | _, .lit v => v
  | _, .op g p q => g (eval x p) (eval x q)

def cost : {n : ℕ} → Gate I n → ℕ
  | _, .bit _ | _, .lit _ => 1
  | _, .op _ p q => cost p + cost q + 1

theorem cost_eq (e : Gate I a) : e.cost = a := by
  induction e with
  | bit | lit => rfl
  | op _ _ _ hp hq => simp [cost,hp,hq]

def both := @op I a b (· && ·)
def either := @op I a b (· || ·)
def imp := @op I a b (fun x y => !x || y)
def same := @op I a b (· == ·)
def nand := @op I a b (fun x y => !(x && y))

section
variable (x : I → Bool) (p : Gate I a) (q : Gate I b)

@[simp] theorem eval_bit (i : I) : eval x (bit i) = x i := rfl
@[simp] theorem eval_lit (v : Bool) : eval x (lit v) = v := rfl
@[simp] theorem eval_both : eval x (both p q) = true ↔ eval x p = true ∧ eval x q = true :=
  Iff.of_eq (Bool.and_eq_true (eval x p) (eval x q))
@[simp] theorem eval_either : eval x (either p q) = true ↔ eval x p = true ∨ eval x q = true :=
  Iff.of_eq (Bool.or_eq_true (eval x p) (eval x q))
@[simp] theorem eval_imp : eval x (imp p q) = true ↔ (eval x p = true → eval x q = true) := by
  change (!eval x p || eval x q) = true ↔ _
  cases eval x p <;> simp
@[simp] theorem eval_same : eval x (same p q) = true ↔ (eval x p = true ↔ eval x q = true) := by
  change (eval x p == eval x q) = true ↔ _
  cases eval x p <;> cases eval x q <;> decide
@[simp] theorem eval_nand : eval x (nand p q) = true ↔ ¬ (eval x p = true ∧ eval x q = true) := by
  change (!(eval x p && eval x q)) = true ↔ _
  cases eval x p <;> cases eval x q <;> decide

end
variable (x : I → Bool)
def recost (h : a = b) (p : Gate I a) : Gate I b := h ▸ p
@[simp] theorem recost_eval (p : Gate I a) (h : a = b) : eval x (recost h p) = eval x p := by cases h; rfl

def chain (g : Bool → Bool → Bool) (e : Bool) (f : J → Gate I a) :
    (l : List J) → Gate I (1 + l.length * (a+1))
  | [] => recost (by simp) (lit e)
  | j::js => recost (by rw [List.length_cons,Nat.succ_mul]; omega)
      (op g (f j) (chain g e f js))

variable (f : J → Gate I a)

theorem chain_and (l : List J) :
    eval x (chain (· && ·) true f l) = true ↔ ∀ i ∈ l, eval x (f i) = true := by
  induction l with
  | nil => simp [chain]
  | cons j l ih =>
    rw [chain,recost_eval]
    change (eval x (f j) && eval x (chain (· && ·) true f l)) = true ↔ _
    simp [ih]

theorem chain_or (l : List J) :
    eval x (chain (· || ·) false f l) = true ↔ ∃ i ∈ l, eval x (f i) = true := by
  induction l with
  | nil => simp [chain]
  | cons j l ih =>
    rw [chain,recost_eval]
    change (eval x (f j) || eval x (chain (· || ·) false f l)) = true ↔ _
    simp [ih]

variable [Fintype J]

def foldSize (s a : ℕ) := 1+s*(a+1)

noncomputable def every : Gate I (foldSize (Fintype.card J) a) :=
  recost (by simp [foldSize]) (chain (· && ·) true f Finset.univ.toList)
noncomputable def someBit : Gate I (foldSize (Fintype.card J) a) :=
  recost (by simp [foldSize]) (chain (· || ·) false f Finset.univ.toList)

@[simp] theorem eval_every :
    eval x (every f) = true ↔ ∀ i, eval x (f i) = true := by
  rw [every,recost_eval,chain_and]
  simp

@[simp] theorem eval_some :
    eval x (someBit f) = true ↔ ∃ i, eval x (f i) = true := by
  rw [someBit,recost_eval,chain_or]
  simp

end Gate
end Grid.Verifier
