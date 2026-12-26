import Grid.LPathMany
import Grid.LBankBoot
import Grid.RegisterDecision
import Grid.RSpaceWidth
import Grid.ClosedBootWords

/-! Initial bank and certificate cap. The length is measured on the
physical input before the budget expression runs. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Closed.Macro
open Grid.Register (initial Op)
open Physical.Wire (certificateLimit)

def power (m : Expr) : ℕ → Expr
  | 0 => .lit 1
  | d+1 => .op .times (power m d) m

theorem power_eval (s : Grid.Register.Store) (m : Expr) (d : ℕ) :
    (power m d).eval s = (m.eval s)^d := by
  induction d with
  | zero => simp [power,Expr.eval]
  | succ d ih => simp [power,Expr.eval,Op.run,ih,pow_succ]

def cap (g : ℕ) : Expr :=
  .op .times (.op .times (.op .plus (.op .times (.lit 2) .length) (.lit 4))
    (.op .plus (.op .times (.lit 4) .length) (.lit 3)))
    (power (.op .plus .length (.lit 4)) g)

theorem cap_eval (x : Stream) (g : ℕ) :
    (cap g).eval (initial x) = certificateLimit x.length g := by
  simp only [cap,power_eval,Expr.eval,initial,Op.run,certificateLimit]
  rfl

def startEnv : Env 3 := ⟨0,2,fun _ => 2,by decide,by decide,fun _ => by exact (by decide : 2 < 3)⟩

theorem safe : Safe startEnv := ⟨by decide,by decide,by decide,fun _ => by exact (by decide : (2 : ℕ) ≠ 1)⟩

theorem init_small (x : Stream) : SmallAll (initial x) x.length :=
  ⟨le_rfl,Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem init_holds (hr : 3 < r) (x : Stream) : Holds startEnv (initial x) (atStart r x.length) := by
  have hn := reg_ne (show 2 < r by omega) (show 0 < r by omega) (by omega)
  simp [Holds,startEnv,initial,atStart,hn,CircuitTape.littleValue]
  exact Function.update_same ..

def width (a n : ℕ) := a*(n+2).size

theorem size_choice {A : ℕ → ℕ} (ha : HasBound (fun m _ => A m)) (g : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, A n + allowance (cap g) n < 2 ^ width a n := by
  obtain ⟨K,d,h⟩ := bound_add ha (allowance_poly (cap g))
  refine ⟨K.size+d+1,by omega,fun n => ?_⟩
  have hh : A n + allowance (cap g) n ≤ K*(n+1)^d := by simpa using h n 0
  exact hh.trans_lt ((pow_wordWidth K d n).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))))

end Grid.LPath
