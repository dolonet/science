import Grid.RegisterSyntax
import Grid.BudgetRunPolynomial

/-! Static bounds for a fixed scalar expression. The loop bound is
computed before any iteration, so a body bound is composed only once
with bounds on the base context, loop index and clipped accumulator. -/
namespace Grid.Register.RSpace
open BudgetRun

def need : Expr → ℕ
  | .lit _ | .length => 0
  | .slot j => j+1
  | .input p | .peek p | .digits p => need p
  | .op _ p q => max (need p) (need q)
  | .branch p q r => max (need p) (max (need q) (need r))
  | .loop n b a p => max (need n) (max (need b) (max (need a) (need p - 2)))

def depth : Expr → ℕ
  | .lit _ | .length | .slot _ => 1
  | .input p | .peek p | .digits p => depth p+1
  | .op _ p q => max (depth p) (depth q)+1
  | .branch p q r => max (depth p) (max (depth q) (depth r))+1
  | .loop n b a p => max (depth n) (max (depth b) (max (depth a) (depth p)))+1

/-- The non-unit costs of word arithmetic are handled separately.
This bound is large enough for scalar sizes and the number of
expression-level transitions, including each visited loop body. -/
def allowance : Expr → ℕ → ℕ
  | .lit v,m => m+v+1
  | .slot _ ,m | .length,m => m+1
  | .input p,m | .peek p,m | .digits p,m => allowance p m+2
  | .op _ p q,m => (allowance p m+allowance q m+3)^2
  | .branch p q r,m => allowance p m+allowance q m+allowance r m+2
  | .loop n b a p,m =>
    let pre := allowance n m+allowance b m+allowance a m+4
    pre+(pre+1)*(allowance p pre+1)

theorem allowance_base (e : Expr) (m : ℕ) : m+1 ≤ allowance e m := by
  induction e generalizing m with
  | lit => simp [allowance]
  | slot | length => rfl
  | input p ih | peek p ih | digits p ih => exact (ih m).trans (Nat.le_add_right _ _)
  | op _ p q hp _ =>
    apply (hp m).trans
    exact (by omega : allowance p m ≤ allowance p m+allowance q m+3).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  | branch p q r hp _ _ => exact (hp m).trans (by simp [allowance]; omega)
  | loop n b a p hn _ _ _ =>
    apply (hn m).trans
    exact ((by omega : allowance n m ≤ allowance n m+allowance b m+allowance a m+4)).trans
      (Nat.le_add_right ..)

theorem allowance_poly (e : Expr) : HasBound (fun m _ => allowance e m) := by
  induction e with
  | lit x => exact bound_add (bound_add bound_first (bound_const x)) (bound_const 1)
  | slot | length => exact bound_add bound_first (bound_const 1)
  | input p ih | peek p ih | digits p ih => exact bound_add ih (bound_const 2)
  | op _ p q hp hq => exact bound_pow 2 (bound_add (bound_add hp hq) (bound_const 3))
  | branch p q r hp hq hr => exact bound_add (bound_add (bound_add hp hq) hr) (bound_const 2)
  | loop n b a p hn hb ha hp =>
    have hb' := bound_add (bound_add (bound_add hn hb) ha) (bound_const 4)
    exact bound_add hb' (bound_mul (bound_add hb' (bound_const 1))
      (bound_add (bound_comp hp hb') (bound_const 1)))

theorem allowance_mono (e : Expr) : Monotone (allowance e) := by
  induction e with
  | lit v => intro m n h; simp [allowance]; omega
  | slot | length => intro m n h; exact Nat.succ_le_succ h
  | input p ih | peek p ih | digits p ih => intro m n h; exact Nat.add_le_add_right (ih h) _
  | op _ p q hp hq => intro m n h; exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hp h) (hq h)) _) _
  | branch p q r hp hq hr =>
    intro m n h; exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (hp h) (hq h)) (hr h)) _
  | loop n b a p hn hb ha hp =>
    intro x y h
    have H := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (hn h) (hb h)) (ha h)) 4
    exact Nat.add_le_add H (Nat.mul_le_mul (Nat.succ_le_succ H) (Nat.succ_le_succ (hp H)))

def Small (s : Store) (n m : ℕ) : Prop :=
  s.input.length ≤ m ∧ s.vector.length ≤ m ∧ ∀ j < n, s.slot j ≤ m

theorem Small.slots {s : Store} {n m k : ℕ} (h : Small s n m) (hk : k ≤ n) : Small s k m :=
  ⟨h.1,h.2.1,fun j hj => h.2.2 j (hj.trans_le hk)⟩

theorem Small.raise {s : Store} {n m k : ℕ} (h : Small s n m) (hk : m ≤ k) : Small s n k :=
  ⟨h.1.trans hk,h.2.1.trans hk,fun j hj => (h.2.2 j hj).trans hk⟩

theorem Small.push {s : Store} {n m v : ℕ} (h : Small s n m) (hv : v ≤ m) :
    Small (s.push v) (n+1) m := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j hj
  cases j with
  | zero => exact hv
  | succ j => exact h.2.2 j (by omega)

end Grid.Register.RSpace
