import Grid.ComplexityClauseCopy

/-! A finite syntax for uniform projections. No instruction embeds a
shape-dependent function. Programs below describe one output address.
All operations act on nonnegative integers. In a truth-table projection
the table length is available as the size of the first input block. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection
structure Input where
  vars : ℕ
  rows : ℕ
  row : ℕ
  slot : ℕ
  index : ℕ
  sign : ℕ

inductive Reg
  | m | k | row | slot | index | sign

def Reg.get (x : Input) : Reg → ℕ
  | .m => x.vars
  | .k => x.rows
  | .row => x.row
  | .slot => x.slot
  | .index => x.index
  | .sign => x.sign

inductive Op
  | add | sub | mul | div | mod | eq | lt

def Op.exec : Op → ℕ → ℕ → ℕ
  | .add,a,b => a+b
  | .sub,a,b => a-b
  | .mul,a,b => a*b
  | .div,a,b => a/b
  | .mod,a,b => a%b
  | .eq,a,b => if a = b then 1 else 0
  | .lt,a,b => if a < b then 1 else 0

inductive Expr
  | lit (c : Fin 8)
  | reg (r : Reg)
  | binary (op : Op) (a b : Expr)
  | branch (test yes no : Expr)

namespace Expr

def eval (x : Input) : Expr → ℕ
  | .lit c => c.val
  | .reg r => r.get x
  | .binary op a b => op.exec (eval x a) (eval x b)
  | .branch test yes no => if eval x test = 1 then eval x yes else eval x no

def size : Expr → ℕ
  | .lit _ | .reg _ => 1
  | .binary _ a b => size a + size b + 1
  | .branch test yes no => size test + size yes + size no + 1

def steps (x : Input) : Expr → ℕ
  | .lit _ | .reg _ => 1
  | .binary _ a b => steps x a + steps x b + 1
  | .branch test yes no => steps x test +
      (if eval x test = 1 then steps x yes else steps x no) + 1

theorem steps_le (x : Input) (e : Expr) : steps x e ≤ size e := by
  induction e with
  | lit | reg => exact le_rfl
  | binary _ a b ha hb => rw [steps,size]; omega
  | branch t a b ht ha hb => rw [steps,size]; split <;> omega

theorem exec_le (op : Op) (a b : ℕ) : op.exec a b ≤ (a+1)*(b+1) := by
  have he : a+b+1 ≤ (a+1)*(b+1) := by
    rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]; have := Nat.zero_le (a*b); omega
  cases op <;> simp only [Op.exec]
  · omega
  · omega
  · exact Nat.mul_le_mul (by omega) (by omega)
  · exact (Nat.div_le_self _ _).trans (by omega)
  · exact (Nat.mod_le _ _).trans (by omega)
  · split <;> omega
  · split <;> omega

theorem value_le {x : Input} {B : ℕ} (hB : 8 ≤ B) (hx : ∀ r : Reg, r.get x < B) (e : Expr) :
    eval x e + 1 ≤ B^size e := by
  have h : 0 < B := by omega
  have hp : ∀ j : ℕ, B^j+1 ≤ B^(j+1) := by
    intro j
    rw [pow_succ]
    have := Nat.mul_le_mul_left (B^j) (show 2 ≤ B by omega)
    have := pow_pos h j
    omega
  induction e with
  | lit c => rw [eval,size,pow_one]; have := c.isLt; omega
  | reg r => rw [eval,size,pow_one]; exact hx r
  | binary op a b ha hb =>
    rw [eval,size]
    apply le_trans _ (hp _)
    rw [pow_add]
    exact Nat.add_le_add_right ((exec_le _ _ _).trans (Nat.mul_le_mul ha hb)) _
  | branch t a b _ht ha hb =>
    rw [eval,size]
    split
    · exact ha.trans (Nat.pow_le_pow_right h (by omega))
    · exact hb.trans (Nat.pow_le_pow_right h (by omega))

def flag : Bool → ℕ | true => 1 | false => 0
def slotCode : Slot → ℕ | none => 0 | some false => 1 | some true => 2

def slotEq (a : Expr) (b : Fin 8) := binary .eq a (.lit b)
def sum := binary .add
def diff := binary .sub
def product := binary .mul
def lt := binary .lt
def eq := binary .eq

theorem branch_eq (x : Input) (a b c d : Expr) :
    eval x (branch (eq a b) c d) = if eval x a = eval x b then eval x c else eval x d := by
  simp only [eval,eq,Op.exec]; split <;> simp_all
theorem branch_lt (x : Input) (a b c d : Expr) :
    eval x (branch (lt a b) c d) = if eval x a < eval x b then eval x c else eval x d := by
  simp only [eval,lt,Op.exec]; split <;> simp_all

end Expr
end Grid.Routing
