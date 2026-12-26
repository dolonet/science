import Grid.FetchCompile

/-! A constraint body only needs the signed addresses, the previous
assignment or two cursors. The occurrence scans are all explicit. -/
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

def inside (D : Tape X l) (x : Arg X k) : Plan X B (k+7) :=
  .flip (scanWindow D (fun y => .flip (eqArg x y)))

def site (D : Tape X l) (r : State X l) (f : Family) (x : Arg X 5) : Plan X B 15 :=
  match f with
  | .translated => .both (inside D x) (inside D (x.add (dir r false).neg))
  | _ => .lift (by decide) (inside D x)

theorem site_plan (P : Port F) (r : State X l) (f : Family) (x : Arg X 5) :
    site D r f x = onSite P r f x := by
  cases f <;> rfl

def mark (D : Tape X l) (r : State X l) (f : Family) (v : Fin X.card → Bool)
    (x : Arg X 5) : Plan X B 16 :=
  .both (site D r f x) (marked D v x)

theorem mark_plan (P : Port F) (r : State X l) (f : Family) (v : Fin X.card → Bool)
    (x : Arg X 5) : mark D r f v x = shade P r f v x := by
  rw [mark,site_plan P]; rfl

def constraint (r : State X l) (f : Family) (p : Query X B i) (u : Link X l) :=
  Node.fork true
    (onField u .pos (fun x => purePlan l (p true (x.add (adjust r f)))))
    (onField u .neg (fun x => purePlan l (p false (x.add (adjust r f)))))

theorem constraint_code (P : Port F) (r : State X l) (f : Family)
    (p : Query X B i) (u : Link X l) :
    code P (constraint r f p u) = lower l (clause P r f p u) := by
  simp only [constraint,code,onField,pure_code,clause,field,each,lower]

def test (D : Tape X l) (r : State X l) (f : Family) (p : Query X B i) :=
  Node.fork true
    (onField r.t .pos (fun x => .flip (purePlan l (p false (x.raise (by decide))))))
    (.fork true
      (onField r.t .neg (fun x => .flip (purePlan l (p true (x.raise (by decide))))))
      (onList D r f.source (fun u => .flip (constraint r f p u))))

theorem test_code (P : Port F) (r : State X l) (f : Family) (p : Query X B i) :
    code P (test D r f p) = lower l (cleanTest P r f p) := by
  have he := list_code P r f.source (fun u => .flip (constraint r f p u))
    (fun u => .flip (clause P r f p u)) (by intro u; rw [code,constraint_code,lower])
  simp only [test,cleanTest,code,lower,he,onField,field,each,pure_code]

def choice (D : Tape X l) (r : State X l) (f : Family) (p : Query X B 12) :=
  Node.flip (test D r f (i:=19) (fun s x =>
    if s then .lift (by decide) (.both (site D r f x) (p s x))
    else alt (.flip (site D r f x)) (p s x)))

theorem choice_code (P : Port F) (r : State X l) (f : Family) (p : Query X B 12) :
    code P (choice D r f p) = lower l (choose P r f p) := by
  rw [choice,code,test_code,Wire.choose,lower]
  simp only [site_plan P]

end Grid.Physical.Fetch
