import Grid.StaticExec
import Grid.RecognizeHard

/-! No expansion is performed by either controller. The outer execution
and every nested prefix agree with their specifications, including the
remaining witness. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

open Run
open Dispatch (Machine Action steps output)
variable (A : Input B d m t)

variable (v : Fin m → Bool) (k : Engine) (z : Focus m t)

section
variable (u : State m t → Family → Direct.Job m → Bool) (o : Oracle m t)
theorem direct_step (s : Machine B) :
    Run.step A v (base A) o z s =
    Run.step A v (Direct.operation A k u) o z s := by
  rcases s with ⟨r|⟨r,x⟩,s⟩
  · rw [Run.step,Run.step]
    cases locate A z r with
    | none => rfl
    | some q =>
      rcases q with ⟨a,b,_,p⟩
      cases p <;> rfl
  · rfl

theorem direct_drive (i : ℕ) (s : Machine B) :
    Run.drive A v (base A) o z i s =
    Run.drive A v (Direct.operation A k u) o z i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [Run.drive,Run.drive,direct_step,ih]

end

def main (k : Engine) (p : Program) (w : List Bool) (i : ℕ) :=
  untilReturn A (fun _ => false) (base A) (invoke A k)
    (Focus.start (Env.ofSub empty) (program k p)) i (.enter [],w)

theorem main_eq (p : Program) (w : List Bool) (i : ℕ) :
    main A k p w i = Direct.state A k p w i := by
  rw [main,early_eq,direct_drive _ _ k _ (solve A),fromSub_exact _ _ _ _ (invocation A k),program_eq]
  rfl

def calculate (bits : List Bool) (h : Legal bits) (k : Engine) (p : Program) (w : List Bool) :=
  output (main (read bits h) k p w (steps bits.length (rank p))).1

theorem calculate_eq (bits : List Bool) (h : Legal bits) (p : Program) (w : List Bool) :
    calculate bits h k p w = Direct.decide bits h k p w := by
  rw [calculate,main_eq,Direct.decide,fast_eq]; rfl

theorem accepts_layout {r : Recognize.Policy} {bits : List Bool}
    (h : RectReader.valid r bits = true) : Legal bits := by
  obtain ⟨_,_,_,_,_,F,_,_,he,_⟩ := (RectReader.exact_port r bits).mp h
  exact legal (F:=F) ⟨bits,he⟩

def checked (r : Recognize.Policy) (k : Engine) (p : Program) (bits w : List Bool) :=
  if h : RectReader.valid r bits then some (calculate bits (accepts_layout h) k p w)
  else none

theorem checked_eq (r : Recognize.Policy) (p : Program) (bits w : List Bool) :
    checked r k p bits w = RectReader.checkRecognition r bits k p w := by
  by_cases h : RectReader.valid r bits = true
  · rw [checked,dif_pos h,RectReader.checkRecognition,if_pos h,checkBits,
      dif_pos ((safe_spec _).mpr (accepts_layout h)),calculate_eq]
  rw [checked,dif_neg h,RectReader.checkRecognition,if_neg h]

end Grid.Physical.Static
