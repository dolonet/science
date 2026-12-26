import Grid.DirectRows

/-! Mask quantifiers using signed lists of numeric cell references. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def window (A : Input B d m t) (p : Arg m → Code B m t) : Code B m t :=
  .many .all A.cells (fun j => p (point j))

theorem window_code (P : Wire.Port F) (p : Arg X.card → Code B X.card l.length)
    (q : Physical.Arg X 3 → Plan X B i)
    (h : ∀ x : Physical.Arg X 3, p x.val = coded (q x) l) :
    window (feed P) p = coded (scanWindow D q) l := by
  apply congrArg (Tree.many .all D.listing.cells)
  funext j
  exact h ((cellArg j).raise (by decide))

def test (A : Input B d m t) (r : State m t) (x : Arg m) : Mask → Code B m t
  | .window => .flip (window A fun y => .flip (.leaf (.equal x y)))
  | .field i s => .flip (field A (rowAt r i) s fun y => .flip (.leaf (.equal x y)))
  | .union U V => join (test A r x U) (test A r x V)
  | .inter U V => .fork true (test A r x U) (test A r x V)
  | .minus U V => .fork true (test A r x U) (.flip (test A r x V))
  | .move U f => test A r (x ++ (dir r f).map SignedRow.flip) U

theorem test_code (P : Wire.Port F) (r : Wire.State X l) (x : Physical.Arg X k) (U : Mask) :
    test (feed P) (erase r) x.val U = coded (Wire.evaluate P r x U) l := by
  induction U generalizing k with
  | window => rfl
  | field i s =>
    rw [test,rowAt_eq,Wire.evaluate,coded_flip]
    congr 1
    apply field_code
    intro y; rfl
  | move U f ih =>
    rw [test,dir_eq,Wire.evaluate]
    exact ih (x.add (Wire.dir r f).neg)
  | _ => simp only [test,Wire.evaluate,coded_flip,coded_both,join_code, *]

def visit (A : Input B d m t) (r : State m t) :
    Mask → (Arg m → Code B m t) → Code B m t
  | .window,p => window A p
  | .field j s,p => field A (rowAt r j) s p
  | .union U V,p => .fork true (visit A r U p) (visit A r V p)
  | .inter U V,p => visit A r U (fun x => join (.flip (test A r x V)) (p x))
  | .minus U V,p => visit A r U (fun x => join (test A r x V) (p x))
  | .move U f,p => visit A r U (fun x => p (x ++ dir r f))

theorem visit_code (P : Wire.Port F) (r : Wire.State X l) (U : Mask)
    (p : Arg X.card → Code B X.card l.length) (q : Physical.Arg X (arity U) → Plan X B i)
    (h : ∀ x : Physical.Arg X (arity U), p x.val = coded (q x) l) :
    visit (feed P) (erase r) U p = coded (Wire.walk P r U q) l := by
  induction U generalizing i p with
  | window => exact window_code P _ _ h
  | field j s => rw [visit,rowAt_eq,Wire.walk]; exact field_code _ _ _ _ _ h
  | union U V a c =>
    rw [visit,Wire.walk,coded_both]
    exact congrArg₂ (Tree.fork true)
      (a _ _ (fun x => h (x.raise (le_max_left _ _))))
      (c _ _ (fun x => h (x.raise (le_max_right _ _))))
  | inter U V a _ | minus U V a _ =>
    rw [visit,Wire.walk]
    apply a
    intro x
    simp only [join_code,coded_flip,test_code,h]
  | move U f a =>
    rw [visit,dir_eq,Wire.walk]
    exact a _ _ (fun x => h (x.add (Wire.dir r f)))

end Grid.Physical.Direct
