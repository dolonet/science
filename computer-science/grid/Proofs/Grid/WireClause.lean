import Grid.WireMask

/-! Indexed access to local constraints and forced literals. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def adjust (r : State X l) : Family → Arg X 2
  | .translated => dir r false
  | _ => ⟨[],by simp⟩

def clause (P : Port F) (r : State X l) (f : Family) (p : Query X B i)
    (u : Link X l) : Plan X B (max (i+1) (i+1)+1) :=
  .both (field P u .pos (fun x => p true (x.add (adjust r f))))
    (field P u .neg (fun x => p false (x.add (adjust r f))))

theorem clause_eq (P : Port F) (r : State X l) (f : Family) (p : Query X B i)
    (u : Link X l) : clause P r f p u = rowTest F (restore D r) f p (view D u) := by
  cases f <;> simp only [clause,rowTest,adjust,field_eq,dir_eq D,deltaArg]

def cleanTest (P : Port F) (r : State X l) (f : Family) (p : Query X B i) :
    Plan X B (clauseGrade i) :=
  .both (field P r.t .pos (fun x => .flip (p false (x.raise (by decide)))))
    (.both (field P r.t .neg (fun x => .flip (p true (x.raise (by decide)))))
      (iterateRows P r f.source (fun u => .flip (clause P r f p u))))

theorem clean_eq (P : Port F) (r : State X l) (f : Family) (p : Query X B i) :
    cleanTest P r f p = noClause F (restore D r) f p := by
  have he := rows_eq P r f.source (fun u => .flip (clause P r f p u))
    (fun u => .flip (rowTest F (restore D r) f p u)) (fun u => congrArg Plan.flip (clause_eq P r f p u))
  simp only [cleanTest,field_eq,he]
  rfl

def onSite (P : Port F) (r : State X l) (f : Family) (x : Arg X 5) : Plan X B 15 :=
  match f with
  | .translated => evaluate P r x (.inter .window (.move .window false))
  | _ => .lift (by decide) (evaluate P r x .window)

theorem site_eq (P : Port F) (r : State X l) (f : Family) (x : Arg X 5) :
    onSite P r f x = active F (restore D r) f x := by
  cases f <;> simp only [onSite,evaluate_eq,active]

def shade (P : Port F) (r : State X l) (f : Family) (v : Fin X.card → Bool)
    (x : Arg X 5) : Plan X B 16 :=
  .both (onSite P r f x) (marked D v x)

theorem shade_eq (P : Port F) (r : State X l) (f : Family) (v : Fin X.card → Bool)
    (x : Arg X 5) : shade P r f v x = color F (restore D r) f v x := by
  rw [shade,color,site_eq]

def choose (P : Port F) (r : State X l) (f : Family) (p : Query X B 12) :
    Plan X B (clauseGrade 19+1) :=
  .flip (cleanTest P r f (i:=19) (fun s x =>
    if s then .lift (by decide) (.both (onSite P r f x) (p s x))
    else alt (.flip (onSite P r f x)) (p s x)))

theorem choose_eq (P : Port F) (r : State X l) (f : Family) (p : Query X B 12) :
    choose P r f p = can F (restore D r) f p := by
  simp only [choose,clean_eq,site_eq]
  rfl

end Grid.Physical.Wire
