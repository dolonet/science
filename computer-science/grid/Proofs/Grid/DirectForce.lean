import Grid.DirectProbe

/-! Occurrences determining new Horn cells and candidate paths. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open SignedHorn

def force (A : Input B d m t) (r : State m t) (f : Family) (p q : Probe B m t) :=
  Tree.flip (.fork true
    (field A r.u .pos fun x => .flip (.fork true (p false x) (.flip (q false x))))
    (.fork true
      (field A r.u .neg fun x => .flip (.fork true (p true x) (.flip (q true x))))
      (visitRows A r f.source fun u =>
        .flip (.fork true (clause A r f p u) (.flip (clause A r f q u))))))

theorem force_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    {p q : Probe B X.card l.length} {a c : Query X B 20}
    (h : Matches l p a) (g : Matches l q c) :
    force (feed P) (erase r) f p q = coded (Wire.needed P r f a c) l := by
  rw [force,Wire.needed,coded_lift,coded_flip,coded_both,coded_both]
  apply congrArg Tree.flip
  apply congrArg₂ (Tree.fork true)
  · apply field_code P r.t
    intro x
    exact congrArg Tree.flip (congrArg₂ (Tree.fork true) (h false (x.raise (by decide)))
      (congrArg Tree.flip (g false (x.raise (by decide)))))
  apply congrArg₂ (Tree.fork true)
  · apply field_code P r.t
    intro x
    exact congrArg Tree.flip (congrArg₂ (Tree.fork true) (h true (x.raise (by decide)))
      (congrArg Tree.flip (g true (x.raise (by decide)))))
  apply rows_code
  intro u
  exact congrArg Tree.flip (congrArg₂ (Tree.fork true) (clause_code P r f h u)
    (congrArg Tree.flip (clause_code P r f g u)))

def choose (A : Input B d m t) (r : State m t) (f : Family) (p : Probe B m t) :=
  Tree.flip (clean A r f (fun s x =>
    if s then .fork true (live A r f x) (p s x)
    else join (.flip (live A r f x)) (p s x)))

theorem choose_code (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    {p : Probe B X.card l.length} {a : Query X B 12} (h : Matches l p a) :
    choose (feed P) (erase r) f p = coded (Wire.choose P r f a) l := by
  rw [choose,Wire.choose,coded_flip]
  apply congrArg Tree.flip
  apply clean_code
  intro s x
  cases s <;> simp only [live_code,h false x,h true x,coded_lift,coded_both,
    join_code,coded_flip,Bool.false_eq_true,if_false,if_true]

end Grid.Physical.Direct
