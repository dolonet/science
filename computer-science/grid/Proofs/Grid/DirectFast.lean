import Grid.DirectRun

/-! Terminating at the first return avoids physically waiting through
the padding used to obtain polynomial bounds. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open Dispatch (Control Machine)

def halted : Control B → Bool
  | .ret [] _ => true
  | _ => false

def execute {α : Type} (f : Dispatch.Action α) (p : Tree α B) : ℕ → Machine B → Machine B
  | 0,v => v
  | k+1,v => if halted v.1 then v else execute f p k (Dispatch.step f p v)

theorem execute_eq {α : Type} (f : Dispatch.Action α) (p : Tree α B) (k : ℕ) (v : Machine B) :
    execute f p k v = Dispatch.drive f p k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [execute]
    split
    · next h =>
      rcases v with ⟨r|⟨(_|⟨a,r⟩),x⟩,s⟩ <;> try contradiction
      exact (Dispatch.finished ..).symm
    rw [ih,Dispatch.drive]

def get (A : Input B d m t) (r : State m t) (f : Family) (a : Job m) :=
  Dispatch.output (execute (base A) (command A r f a)
    (Dispatch.steps A.bits.length 38) (.enter [],[])).1

theorem get_eq (A : Input B d m t) : get A = solve A := by
  funext r f a
  rw [get,solve,execute_eq]

def fast (A : Input B d m t) (b : Engine) (p : Program) (s : List Bool) :=
  let q := gen A b ⟨none,none,none,none,none,none⟩ p
  let k := Dispatch.steps A.bits.length (rank p)
  Dispatch.output (execute (operation A b (get A)) q k (.enter [],s)).1

def decide (bits : List Bool) (h : Legal bits) (b : Engine) (p : Program) (s : List Bool) :=
  fast (read bits h) b p s

theorem fast_eq (A : Input B d m t) (b : Engine) (p : Program) (s : List Bool) :
    fast A b p s = result A b p s := by
  simp only [fast,get_eq,execute_eq]; rfl

theorem decide_eq (P : Wire.Port F) (b : Engine) (p : Program) (s : List Bool) :
    decide P.bits (legal P) b p s = Fetch.runTape P b p s := by
  rw [decide,fast_eq]; exact run_eq P b p s

end Grid.Physical.Direct
