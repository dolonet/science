import Grid.RouterCost

/-! A single counter suffices to address the output of either reduction.
For clause blocks we compile mixed-radix decoding into the expression.
The program for the truth-table block already takes a flat address. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection ThreeSAT Expr

def substitute (f : Reg → Expr) : Expr → Expr
  | .lit c => .lit c
  | .reg r => f r
  | .binary op e g => .binary op (substitute f e) (substitute f g)
  | .branch t e g => .branch (substitute f t) (substitute f e) (substitute f g)

theorem substitute_eval {f : Reg → Expr} {x y : Input}
    (h : ∀ r : Reg, eval x (f r) = r.get y) (e : Expr) :
    eval x (substitute f e) = eval y e := by
  induction e with
  | lit => rfl
  | reg r => exact h r
  | binary _ a b ha hb => simp only [substitute,eval,ha,hb]
  | branch t a b ht ha hb => simp only [substitute,eval,ht,ha,hb]

def input (m k j : ℕ) : Input := ⟨m,k,j,0,0,0⟩

namespace Clause

def arity := sum base (.lit 3)
def half := binary .div row (.lit 2)
def position := binary .div half arity

def unpack : Reg → Expr
  | .m => .reg .m
  | .k => .reg .k
  | .row => binary .div position (.lit 3)
  | .slot => binary .mod position (.lit 3)
  | .index => binary .mod half arity
  | .sign => binary .mod row (.lit 2)

def flat := substitute unpack program

theorem digits {x N : ℕ} (a : ℕ) (h : x < N) :
    (N*a+x)/N = a ∧ (N*a+x)%N = x := by
  have he := Nat.mod_add_div (N*a+x) N
  rw [Nat.add_comm] at he
  exact flatten (Nat.mod_lt _ (by omega)) h he

theorem unpack_eval (s : Shape) (p : Port (expand s)) (r : Reg) :
    eval (input s.1 s.2 (addr _ p)) (unpack r) = r.get (feed s p) := by
  have h := digits ((expand s).1 * (3 * p.1.val + slotCode p.2.1) + p.2.2.1.val)
    (flag_lt p.2.2.2)
  have hi := digits (3 * p.1.val + slotCode p.2.1) p.2.2.1.isLt
  have hr := digits p.1.val (slot_lt p.2.1)
  cases r
  · rfl
  · rfl
  · change addr _ p / 2 / (expand s).1 / 3 = p.1.val
    rw [addr,h.1,hi.1,hr.1]
  · change addr _ p / 2 / (expand s).1 % 3 = slotCode p.2.1
    rw [addr,h.1,hi.1,hr.2]
  · change addr _ p / 2 % (expand s).1 = p.2.2.1.val
    rw [addr,h.1,hi.2]
  · exact h.2

theorem flat_eval (s : Shape) (p : Port (expand s)) :
    eval (input s.1 s.2 (addr _ p)) flat = code (addr s) (clauseRoute s p) :=
  (substitute_eval (unpack_eval s p) program).trans (correct s p)

end Clause

def execute (e : Expr) (m k : ℕ) (data : ℕ → Bool) (j : ℕ) : Bool :=
  output e (input m k j) data

def cost (e : Expr) (m k n : ℕ) :=
  ∑ j ∈ Finset.range n, (steps (input m k j) e + 2)

theorem cost_bound (e : Expr) (m k n : ℕ) : cost e m k n ≤ (size e+2)*n := by
  have h := Finset.sum_le_card_nsmul (Finset.range n)
    (fun j => steps (input m k j) e + 2) (size e+2)
    (fun j _ => Nat.add_le_add_right (steps_le _ _) 2)
  simpa only [cost,nsmul_eq_mul,Finset.card_range,mul_comm,Nat.cast_id] using h

end Grid.Routing
