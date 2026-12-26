import Grid.DirectState

/-! Local requests indexed only by the number of cells. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open SignedHorn
abbrev Cursor (m : ℕ) := Fin (2*m)
abbrev Vector (m : ℕ) := {v : List Bool // v.length = m}

inductive Job (m : ℕ) where
  | active (j : Fin m)
  | edge (u v : Cursor m)
  | empty
  | propagate (kind : Kind) (v : Vector m) (j : Fin m)
  | final (kind : Kind) (v : Vector m)
  | image (s : List Bool)

def question : Fetch.Job X → Job X.card
  | .active j => .active j
  | .edge a c => .edge a c
  | .empty => .empty
  | .propagate k v j => .propagate k v j
  | .final k v => .final k v
  | .image s => .image s

end Grid.Physical.Direct
