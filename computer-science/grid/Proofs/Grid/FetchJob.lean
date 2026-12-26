import Grid.FetchHorn

/-! The six kinds of local question. Every one has height at most
38, including the last test after a propagation pass. -/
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

open SignedHorn

inductive Job (X : Finset (Point (Fin d))) where
  | active (j : Fin X.card)
  | edge (u v : CursorIndex X)
  | empty
  | propagate (kind : Kind) (v : Vec X) (j : Fin X.card)
  | final (kind : Kind) (v : Vec X)
  | image (t : List Bool)

def grade : Job X → ℕ
  | .active _ => 15
  | .edge .. => 32
  | .empty => clauseGrade 19+1
  | .propagate .. => 38
  | .final .. => clauseGrade 20
  | .image .. => clauseGrade 17

theorem grade_bound (a : Job X) : grade a ≤ 38 := by
  cases a <;> simp only [grade] <;> decide

def formula (P : Port F) (r : State X l) (f : Family) : (a : Job X) → Plan X B (grade a)
  | .active j => live P r f j
  | .edge u v => transition P r f u v
  | .empty => Wire.choose P r f emptyQuery
  | .propagate k v j => Wire.change P r f k v j
  | .final k v => cleanTest P r f (lastRound P r f v k)
  | .image t =>
    let v := fun j : Fin X.card => (t.get? j.val).getD false
    cleanTest P r f (i:=17) (fun u x => invert (!u) (shade P r f v x))

def command (D : Tape X l) (r : State X l) (f : Family) : Job X → Node X l
  | .active j => atCell D r f j
  | .edge u v =>
    .fork true (atCell D r f (low (X:=X) u))
      (.fork true (atCell D r f (low (X:=X) v)) (choice D r f (offered u v)))
  | .empty => choice D r f emptyQuery
  | .propagate k v j => updateCell D r f k v j
  | .final k v => test D r f (finalQuery D r f v k)
  | .image t =>
    let v := fun j : Fin X.card => (t.get? j.val).getD false
    test D r f (i:=17) (fun u x => invert (!u) (mark D r f v x))

theorem command_code (P : Port F) (r : State X l) (f : Family) (a : Job X) :
    code P (command D r f a) = lower l (formula P r f a) := by
  cases a with
  | active j => exact cell_code P r f j
  | edge u v => rw [command,code,cell_code,code,cell_code,choice_code]; rfl
  | empty => exact choice_code _ _ _ _
  | propagate k v j => exact update_code P r f k v j
  | final k v => exact final_code P r f k v
  | image t => simp only [command,formula,test_code,mark_plan P]

def perform (P : Port F) (r : State X l) (f : Family) (a : Job X) :=
  issue P (operation P .plain) (command D r f a) [] 38

def getBit (P : Port F) (r : State X l) (f : Family) (a : Job X) :=
  output (perform P r f a).value.1

theorem perform_spec (P : Port F) (r : State X l) (f : Family) (a : Job X) :
    getBit P r f a = answer P (formula P r f a) ∧
    (perform P r f a).reads ≤ reloadCap P.bits.length 38 ∧
    ∀ t, depth (turns P (operation P .plain) (command D r f a) t (.enter [],[]) 0).value.1 ≤ 38 := by
  have hh : (code P (command D r f a)).height ≤ 38 := by
    rw [command_code]
    exact (lower_cost _).2.trans ((live_le _).trans (grade_bound a))
  have hv := issue_spec P (operation P .plain) (command D r f a) [] hh
  refine ⟨?_,hv.2⟩
  rw [getBit,perform,hv.1,command_code,lower_eval]
  rfl

end Grid.Physical.Fetch
