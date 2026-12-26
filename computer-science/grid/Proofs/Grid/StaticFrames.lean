import Grid.StaticReservation

/-! The outer and inner location frames coexist at an inner step.
Each call uses the actual environment at the reached instruction.
All coefficients below depend only on the closed outer script. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}
open Run
open Dispatch (Mark Stack)
variable (A : Input B d m t)

def first (p : Script 0 0) : Focus m t := Focus.start (Env.ofSub empty) p

def second (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) : Focus m t :=
  Focus.start (Env.ofSub (bind u.asSub j)) (subroutine r l (tag j))

def sizeCode (p : Script 0 0) := height p + width calls p

theorem reached (p : Script 0 0) (s : Stack B) (u : Env a b m t) (r : State a b)
    (l : Family) (j : Direct.Job m)
    (h : locate A (first p) s = some (Focus.start u (.consult r l))) :
    names (second u r l j) + height (second u r l j).script +
      width noneDue (second u r l j).script ≤ width calls p :=
  (call_bound r l (tag j)).trans (locate_width A calls _ _ _ h)

theorem both_locations (hB : B ≤ A.bits.length) (p : Script 0 0) (s : Stack B)
    (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m)
    (h : locate A (first p) s = some (Focus.start u (.consult r l)))
    (y : Stack B) (z : Focus m t) (hz : locate A (second u r l j) y = some z) :
    (locationFrame B (first p) (Focus.start u (.consult r l)) s).length +
      (locationFrame B (second u r l j) z y).length ≤
        (9*sizeCode p+6)*(A.bits.length+2).size := by
  have h₁ := locationFrame_log A _ _ _ h hB
  have h₂ := locationFrame_log A _ _ _ hz hB
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have hc := reached A p s u r l j h
  have ho : frameWords (first (m:=m) (t:=t) p) = 2*0 + 3*height p+1 := rfl
  rw [ho,frameWords,sizeCode]
  omega

theorem inner_compare (p : Script 0 0) (s : Stack B)
    (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m)
    (h : locate A (first p) s = some (Focus.start u (.consult r l)))
    (y : Stack B) (v : Env c e m t) (x z : Direct.Arg c)
    (hc : locate A (second u r l j) y = some (Focus.start v (.equal x z))) :
    (v.asSub.arg x).length + (v.asSub.arg z).length ≤ width calls p := by
  have ha := reached A p s u r l j h
  rw [argument_lengths]
  have hw : x.length+z.length ≤ width noneDue (second u r l j).script :=
    locate_width A noneDue _ _ _ hc
  omega

theorem outer_compare (p : Script 0 0) (s : Stack B) (v : Env a b m t) (x z : Direct.Arg a)
    (h : locate A (first p) s = some (Focus.start v (.equal x z))) :
    (v.asSub.arg x).length + (v.asSub.arg z).length ≤ width calls p := by
  rw [argument_lengths]
  exact locate_width A calls _ _ _ h

end Grid.Physical.Static
