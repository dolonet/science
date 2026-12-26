import Grid.DirectLoops

/-! Binding candidate rows and checking polarity. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def visitRows (A : Input B d m t) (r : State m t) (s : Source)
    (p : Link m t → Code B m t) : Code B m t :=
  match s with
  | .input => raw A .all (fun i => p (some (.inl i)))
  | .proposed => .many .all A.cells fun i => .many .all A.cells fun j =>
    join (.flip (shifts A r (i,j))) (p (some (.inr (r.a,r.b,(i,j)))))

theorem join_code (p : Plan X B i) (q : Plan X B j) (l : List (Raw (Fin d) B)) :
    coded (alt p q) l = join (coded p l) (coded q l) := rfl

theorem rows_code (P : Wire.Port F) (r : Wire.State X l) (s : Source)
    (p : Link X.card l.length → Code B X.card l.length) (q : Wire.Link X l → Plan X B i)
    (h : ∀ u, p (eraseRow u) = coded (q u) l) :
    visitRows (feed P) (erase r) s p = coded (Wire.iterateRows P r s q) l := by
  cases s with
  | input =>
    rw [visitRows,Wire.iterateRows,coded_lift]
    apply raw_plan
    intro a; exact h (some (.inl a))
  | proposed =>
    rw [visitRows,Wire.iterateRows,coded,Dispatch.lower,relabel]
    apply congrArg (Tree.many .all D.listing.cells)
    funext a
    rw [Dispatch.lower,relabel]
    apply congrArg (Tree.many .all D.listing.cells)
    funext c
    exact congrArg₂ join (congrArg Tree.flip (shifts_code P r (a,c)))
      (h (some (.inr (r.a,r.b,(a,c)))))

def size (A : Input B d m t) (u : Link m t) (s : Side) :=
  let z := origin u s
  (Dispatch.counted (numberAt A.bits (z.map Fin.val) s) 0 0 (A.len z s) 1).value

theorem size_code (P : Wire.Port F) (u : Wire.Link X l) (s : Side) :
    size (feed P) (eraseRow u) s = Wire.size P u s := by
  rw [size,origin_eq,← (Dispatch.entries_spec P u s).1,Dispatch.entries]
  cases Wire.originAt u s <;> rfl

def narrow (A : Input B d m t) (u : Link m t) : Signed.Case → Bool
  | .two => decide (size A u .pos + size A u .neg ≤ 2)
  | .horn .horn => decide (size A u .neg ≤ 1)
  | .horn .dualHorn => decide (size A u .pos ≤ 1)
  | .general => true

theorem narrow_code (P : Wire.Port F) (u : Wire.Link X l) (a : Signed.Case) :
    narrow (feed P) (eraseRow u) a = Wire.narrow P u a := by
  cases a with
  | horn k => cases k <;> simp only [narrow,Wire.narrow,size_code]
  | _ => simp only [narrow,Wire.narrow,size_code]

end Grid.Physical.Direct
