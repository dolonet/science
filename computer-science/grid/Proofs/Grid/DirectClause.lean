import Grid.DirectOuter

/-! Generating local clauses directly at signed occurrence addresses. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

abbrev Probe (B m t : ℕ) := Bool → Arg m → Code B m t

def Matches (l : List (Raw (Fin d) B)) (p : Probe B X.card l.length) (q : Query X B i) :=
  ∀ s (x : Physical.Arg X 5), p s x.val = coded (q s x) l

def adjust (r : State m t) : Family → Arg m
  | .translated => dir r false
  | _ => []

theorem adjust_eq (r : Wire.State X l) (f : Family) :
    adjust (erase r) f = (Wire.adjust r f).val := by
  cases f <;> simp only [adjust,Wire.adjust,dir_eq]

def clause (A : Input B d m t) (r : State m t) (f : Family)
    (p : Probe B m t) (u : Link m t) :=
  Tree.fork true
    (field A u .pos (fun x => p true (x ++ adjust r f)))
    (field A u .neg (fun x => p false (x ++ adjust r f)))

theorem clause_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    {p : Probe B X.card l.length} {q : Query X B i} (h : Matches l p q)
    (u : Wire.Link X l) :
    clause (feed P) (erase r) f p (eraseRow u) = coded (Wire.clause P r f q u) l := by
  rw [clause,adjust_eq,Wire.clause,coded_both]
  congr 1 <;> apply field_code <;> intro x
  · exact h true (x.add (Wire.adjust r f))
  · exact h false (x.add (Wire.adjust r f))

def clean (A : Input B d m t) (r : State m t) (f : Family) (p : Probe B m t) :=
  Tree.fork true (field A r.u .pos (fun x => .flip (p false x)))
    (.fork true (field A r.u .neg (fun x => .flip (p true x)))
      (visitRows A r f.source (fun u => .flip (clause A r f p u))))

theorem clean_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    {p : Probe B X.card l.length} {q : Query X B i} (h : Matches l p q) :
    clean (feed P) (erase r) f p = coded (Wire.cleanTest P r f q) l := by
  rw [clean,Wire.cleanTest,coded_both,coded_both]
  apply congrArg₂ (Tree.fork true)
  · apply field_code P r.t
    intro x; exact congrArg Tree.flip (h false (x.raise (by decide)))
  apply congrArg₂ (Tree.fork true)
  · apply field_code P r.t
    intro x; exact congrArg Tree.flip (h true (x.raise (by decide)))
  apply rows_code
  intro u
  exact congrArg Tree.flip (clause_code P r f h u)

def live (A : Input B d m t) (r : State m t) (f : Family) (x : Arg m) :=
  match f with
  | .translated => test A r x (.inter .window (.move .window false))
  | _ => test A r x .window

theorem live_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (x : Physical.Arg X 5) :
    live (feed P) (erase r) f x.val = coded (Wire.onSite P r f x) l := by
  cases f <;> simp only [live,Wire.onSite,test_code,coded_lift]

def color (A : Input B d m t) (r : State m t) (f : Family) (v : Fin m → Bool)
    (x : Arg m) :=
  Tree.fork true (live A r f x) (.flip (.many .all A.cells (fun j =>
    .flip (.fork true (.leaf (.equal x (point j))) (.leaf (.bit (v j)))))))

theorem color_code (P : Wire.Port F) (r : Wire.State X l) (f : Family) (v : Fin X.card → Bool)
    (x : Physical.Arg X 5) :
    color (feed P) (erase r) f v x.val = coded (Wire.shade P r f v x) l := by
  rw [color,live_code]; rfl

end Grid.Physical.Direct
