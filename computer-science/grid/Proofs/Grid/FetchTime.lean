import Grid.FetchLedger
import Grid.BudgetRunPolynomial

/-! Composition of control, directory movement and request charges.
Pad every call of a nested job to its own uniform bound. The sums
in the observer are proof devices, outside the live state. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def ticks (M g : ℕ) := steps M g * (1 + jobCap M * steps M 38)

def work (M g : ℕ) :=
  ticks M g + movement M g (g+38) +
    steps M g * jobCap M * movement M 38 (g+38)

def charge (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  let v := measure P b (root D b p) s (rank p)
  let M := P.bits.length
  steps M (rank p) + v.calls*steps M 38 + v.moves +
    v.calls*movement M 38 (rank p+38)

theorem charge_le (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    charge P b p s ≤ work P.bits.length (rank p) := by
  have hh : (code P (root D b p)).height ≤ rank p := by
    rw [root,gen_code]; exact compile_height _ _ _ _
  have hk : bounded (rank p+38) (code P (root D b p)) := by
    rw [root,gen_code]; exact compile_short _ _ _ _ (Nat.le_add_right ..)
  obtain ⟨hm,hc⟩ := measure_bound P b _ s hh hk
  unfold charge work ticks
  rw [mul_add,mul_one,← mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) hm) (Nat.mul_le_mul_right _ hc)

theorem pad (P : Port F) (r : State X l) (f : Family) (a : Job X) (g : ℕ) :
    (measure P .plain (command D r f a) [] 38).moves ≤
      movement P.bits.length 38 (g+38) := by
  have hh : (code P (command D r f a)).height ≤ 38 := by
    rw [command_code]
    exact (lower_cost _).2.trans ((live_le _).trans (grade_bound a))
  have hk : bounded (g+38) (code P (command D r f a)) := by
    rw [command_code]
    exact lower_short _ ((grade_bound a).trans (Nat.le_add_left ..))
  exact (measure_bound P .plain _ [] hh hk).1

open BudgetRun

theorem polyStep (g : ℕ) : HasBound (fun M _ => steps M g) :=
  bound_mul (bound_const 2) (bound_pow g (bound_add bound_first (bound_const 4)))

theorem polyCap : HasBound (fun M _ => jobCap M) :=
  bound_add (bound_add (bound_mul bound_first bound_first)
    (bound_mul (bound_const 5) bound_first)) (bound_const 4)

theorem polyMovement (g k : ℕ) : HasBound (fun M _ => movement M g k) := by
  have ha : HasBound (fun M _ => accesses M) :=
    bound_add (bound_const 2) (bound_mul (bound_mul (bound_const 2) bound_first)
      (bound_add bound_first (bound_const 1)))
  have hb : HasBound (fun M _ => reloadCap M g) :=
    bound_mul (polyStep g) (bound_mul (bound_const (g+1)) ha)
  have hc : HasBound (fun M _ => 2*M) := bound_mul (bound_const 2) bound_first
  have hq : HasBound (fun M _ => queryMoves M k) :=
    bound_add hc (bound_mul (bound_mul hc (bound_const k)) bound_first)
  exact bound_add (bound_mul hb hc) (bound_mul (polyStep g) hq)

theorem polynomial (g : ℕ) :
    ∃ C e : ℕ, ∀ M, work M g + certificateLimit M g ≤ C*(M+1)^e := by
  have ht : HasBound (fun M _ => ticks M g) :=
    bound_mul (polyStep g) (bound_add (bound_const 1) (bound_mul polyCap (polyStep 38)))
  have hw : HasBound (fun M _ => work M g) :=
    bound_add (bound_add ht (polyMovement g _))
      (bound_mul (bound_mul (polyStep g) polyCap) (polyMovement 38 _))
  have hc : HasBound (fun M _ => certificateLimit M g) :=
    bound_mul (bound_mul (bound_add (bound_mul (bound_const 2) bound_first) (bound_const 4))
      (bound_add (bound_mul (bound_const 4) bound_first) (bound_const 3)))
      (bound_pow g (bound_add bound_first (bound_const 4)))
  obtain ⟨C,e,h⟩ := bound_add hw hc
  exact ⟨C,e,fun M => h M 0⟩

end Grid.Physical.Fetch
