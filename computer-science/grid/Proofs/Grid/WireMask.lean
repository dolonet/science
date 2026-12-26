import Grid.WireLoops

/-! Mask tests using only the two addresses of each shift. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def dir (r : State X l) (f : Bool) : Arg X 2 :=
  if f then displacement r else (displacement r).neg

theorem dir_eq (D : Tape X l) (r : State X l) (f : Bool) :
    dir r f = direction D (restore D r) f := by
  simp only [dir,displacement_eq D,direction]

def evaluate (P : Port F) (r : State X l) :
    {k : ℕ} → Arg X k → (A : Mask) → Plan X B (probeGrade k A)
  | _, x, .window => .flip (scanWindow D (fun y => .flip (eqArg x y)))
  | _, x, .field i s => .flip (field P (get r i) s (fun y => .flip (eqArg x y)))
  | _, x, .union A C => alt (evaluate P r x A) (evaluate P r x C)
  | _, x, .inter A C => .both (evaluate P r x A) (evaluate P r x C)
  | _, x, .minus A C => .both (evaluate P r x A) (.flip (evaluate P r x C))
  | _, x, .move A f => evaluate P r (x.add (dir r f).neg) A

theorem evaluate_eq (P : Port F) (r : State X l) (x : Arg X k) (A : Mask) :
    evaluate P r x A = probe F (restore D r) x A := by
  induction A generalizing k <;> simp only [evaluate,probe,field_eq,get_eq,dir_eq D, *]

def walk (P : Port F) (r : State X l) :
    {i : ℕ} → (A : Mask) → (Arg X (arity A) → Plan X B i) → Plan X B (visitGrade i A)
  | _, .window, p => scanWindow D p
  | _, .field j s, p => field P (get r j) s p
  | _, .union A C, p =>
    .both (walk P r A (fun x => p (x.raise (le_max_left _ _))))
      (walk P r C (fun x => p (x.raise (le_max_right _ _))))
  | _, .inter A C, p =>
    walk P r A (fun x => alt (.flip (evaluate P r x C)) (p x))
  | _, .minus A C, p => walk P r A (fun x => alt (evaluate P r x C) (p x))
  | _, .move A f, p => walk P r A (fun x => p (x.add (dir r f)))

theorem walk_eq (P : Port F) (r : State X l) (A : Mask) (p : Arg X (arity A) → Plan X B i) :
    walk P r A p = visit F (restore D r) A p := by
  induction A generalizing i <;> simp only [walk,visit,field_eq,get_eq,evaluate_eq,dir_eq D, *]

def narrow (P : Port F) (u : Link X l) : Signed.Case → Bool
  | .two => decide (size P u .pos + size P u .neg ≤ 2)
  | .horn .horn => decide (size P u .neg ≤ 1)
  | .horn .dualHorn => decide (size P u .pos ≤ 1)
  | .general => true

theorem narrow_eq (P : Port F) (u : Link X l) (a : Signed.Case) :
    narrow P u a = rowWidth F (view D u) a := by
  cases a with
  | horn k => cases k <;> simp [narrow,rowWidth,size_eq]
  | _ => simp [narrow,rowWidth,size_eq]

def includeIn (P : Port F) (r : State X l) (A C : Mask) :=
  walk P r A (fun x => evaluate P r x C)

def askPoint (r : State X l) (f : Bool) : Arg X 3 :=
  if f then (point r).add (displacement r) else (point r).raise (by decide)

def inspect (P : Port F) (r : State X l) : (t : Scan.Test) → Plan X B (atomGrade t)
  | .yes => .bit true
  | .member A f => evaluate P r (askPoint r f) A
  | .subset A C => includeIn P r A C
  | .apart A C => walk P r A (fun x => .flip (evaluate P r x C))
  | .nonempty A => .flip (walk P r A (fun _ => .bit false))
  | .narrow k => iterateRows P r .proposed (fun u => .bit (narrow P u k))
  | .equal A C => .both (includeIn P r A C) (includeIn P r C A)

theorem inspect_eq (P : Port F) (r : State X l) (t : Scan.Test) :
    inspect P r t = test F (restore D r) t := by
  cases t with
  | narrow k =>
    rw [inspect,test]
    apply rows_eq
    intro a
    rw [narrow_eq]
  | _ => simp only [inspect,test,includeIn,sub,walk_eq,evaluate_eq,askPoint,memberArg,
      point_eq D,displacement_eq D]

end Grid.Physical.Wire
