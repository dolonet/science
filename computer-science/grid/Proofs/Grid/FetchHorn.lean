import Grid.FetchClause

/-! Addressed Horn and dual Horn rounds. Both use the same rereading
code for a row. A vector query is an indexed bit scan. -/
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

def force (D : Tape X l) (r : State X l) (f : Family) (p q : Query X B 20) :=
  Node.flip (.fork true
    (onField r.t .pos (fun x => .flip (purePlan l (unit p q false x))))
    (.fork true (onField r.t .neg (fun x => .flip (purePlan l (unit p q true x))))
      (onList D r f.source (fun u =>
        .flip (.fork true (constraint r f p u) (.flip (constraint r f q u)))))))

theorem force_code (P : Port F) (r : State X l) (f : Family) (p q : Query X B 20) :
    code P (force D r f p q) = lower l (needed P r f p q) := by
  have he := list_code P r f.source (fun u =>
      .flip (.fork true (constraint r f p u) (.flip (constraint r f q u))))
    (fun u => .flip (.both (clause P r f p u) (.flip (clause P r f q u))))
    (by intro u; rw [code,code,constraint_code,code,constraint_code]; rfl)
  simp only [force,needed,code,lower,he,onField,field,each,pure_code]

def premise (D : Tape X l) (r : State X l) (f : Family) (v : Fin X.card → Bool) :
    Kind → Query X B 20
  | .horn => fun s x =>
    if s then .lift (by decide) (mark D r f v x) else .lift (by decide) (.bit true)
  | .dualHorn => fun s x =>
    if s then .lift (by decide) (site D r f x)
    else .lift (by decide) (alt (.flip (site D r f x)) (mark D r f v x))

def finalQuery (D : Tape X l) (r : State X l) (f : Family) (v : Vec X) :
    Kind → Query X B 20
  | .horn => fun s x =>
    .lift (by decide) (invert (!s) (mark D r f (atBit (X:=X) v) x))
  | .dualHorn => fun s x =>
    if s then .lift (by decide)
      (.both (site D r f x) (.flip (mark D r f (atBit (X:=X) v) x)))
    else .lift (by decide)
      (alt (.flip (site D r f x)) (mark D r f (atBit (X:=X) v) x))

def atCell (D : Tape X l) (r : State X l) (f : Family) (j : Fin X.card) :=
  purePlan l (site D r f ((cellArg j).raise (by decide)))

theorem cell_code (P : Port F) (r : State X l) (f : Family) (j : Fin X.card) :
    code P (atCell D r f j) = lower l (live P r f j) := by
  rw [atCell,pure_code,site_plan P]; rfl

def updateCell (D : Tape X l) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) :=
  Node.fork true (atCell D r f j)
    (eitherNode (.leaf (.bit (atBit (X:=X) v j)))
      (force D r f (premise D r f (atBit (X:=X) v) kind) (excludeAt j kind)))

theorem update_code (P : Port F) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) :
    code P (updateCell D r f kind v j) = lower l (Wire.change P r f kind v j) := by
  rw [updateCell,code,cell_code,eitherNode,code,code,code,code,code,force_code,Wire.change]
  cases kind <;> simp only [premise,condition,mark_plan P,site_plan P] <;> rfl

theorem final_code (P : Port F) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) :
    code P (test D r f (finalQuery D r f v kind)) =
      lower l (cleanTest P r f (lastRound P r f v kind)) := by
  rw [test_code]
  cases kind <;> simp only [finalQuery,lastRound,mark_plan P,site_plan P]

end Grid.Physical.Fetch
