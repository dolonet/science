import Grid.DirectClause
import Grid.DirectCall

/-! Literal queries for propagation, paths and complete images. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open SignedHorn

def cell (v : Vector m) (i : Fin m) := v.val.get (i.cast v.property.symm)

def exclude (j : Fin m) (k : Kind) : Probe B m t :=
  fun s x =>
    let no := Tree.flip (.leaf (.equal x (point j)))
    let yes := Tree.leaf (.bit true)
    match k with
    | .horn => if s then yes else no
    | .dualHorn => if s then no else yes

theorem exclude_code (j : Fin X.card) (k : Kind) :
    Matches l (exclude j k) (excludeAt (X:=X) j k) := by
  intro s x
  cases k <;> cases s <;> rfl

def lit (z : Cursor m) (s : Bool) (x : Arg m) : Code B m t :=
  .fork true (.leaf (.equal x (point (callCell z)))) (.leaf (.bit (decide (s = decide (z.val%2 = 1)))))

def edge (u v : Cursor m) : Probe B m t :=
  fun s x => join (lit u s x) (lit (callFlip v) s x)

theorem edge_code (u v : Cursor X.card) :
    Matches l (edge u v) (offered (X:=X) u v) := by
  intro s x; rfl

def antecedent (A : Input B d m t) (r : State m t) (f : Family) (v : Vector m) :
    Kind → Probe B m t
  | .horn => fun s x =>
    if s then color A r f (cell v) x else .leaf (.bit true)
  | .dualHorn => fun s x =>
    if s then live A r f x
    else join (.flip (live A r f x)) (color A r f (cell v) x)

theorem antecedent_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (v : Vector X.card) (k : Kind) :
    Matches l (antecedent (feed P) (erase r) f v k)
      (Wire.condition P r f (atBit (X:=X) v) k) := by
  intro s x
  cases k <;> cases s <;>
    simp only [antecedent,Wire.condition,Bool.false_eq_true,if_false,if_true,
      coded_lift,join_code,coded_flip,live_code,color_code] <;> rfl

def finalCheck (A : Input B d m t) (r : State m t) (f : Family) (v : Vector m) :
    Kind → Probe B m t
  | .horn => fun s x => inv (!s) (color A r f (cell v) x)
  | .dualHorn => fun s x =>
    if s then .fork true (live A r f x) (.flip (color A r f (cell v) x))
    else join (.flip (live A r f x)) (color A r f (cell v) x)

theorem final_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (v : Vector X.card) (k : Kind) :
    Matches l (finalCheck (feed P) (erase r) f v k) (Wire.lastRound P r f v k) := by
  intro s x
  cases k <;> cases s <;>
    simp only [finalCheck,Wire.lastRound,Bool.false_eq_true,if_false,if_true,
      coded_lift,join_code,coded_flip,coded_both,live_code,color_code,inv_code] <;> rfl

end Grid.Physical.Direct
