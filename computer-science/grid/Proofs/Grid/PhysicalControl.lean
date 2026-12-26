import Grid.PhysicalTest

/-! Continuation combinators that retain the raw program's individual
read and branch instructions. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def invert (b : Bool) (a : Plan X B i) : Plan X B (i+1) :=
  if b then a.flip else .lift (Nat.le_succ _) a

theorem invert_answer (a : Plan X B i) (b : Bool) :
    (invert b a).answer D = (a.answer D != b) := by
  cases b <;> simp [invert,Plan.answer]

def binary (b : Engine) (w : Bool) (p : Plan X B i) (q : Plan X B j) :
    Plan X B (max (i+1) (j+1)+2) :=
  if b.reverse = w then alt p q else .lift (by omega) (.both p q)

theorem binary_answer (b : Engine) (w : Bool) (p : Plan X B i) (q : Plan X B j) :
    (binary b w p q).answer D = connect b w (p.answer D) (q.answer D) := by
  unfold binary connect
  split
  · exact Bool.eq_iff_iff.mpr ((alt_hit _ _).trans (by rw [Bool.or_eq_true]))
  · rfl

def complement : Fold → Bool
  | .all => false
  | .any => true

def ctrl {α : Type} (f : Fold) (loop : (α → Plan X B (i+1)) → Plan X B j)
    (p : α → Plan X B i) : Plan X B (j+1) :=
  invert (complement f) (loop (fun x => invert (complement f) (p x)))

theorem ctrl_spec {α : Type} (f : Fold)
    (loop : (α → Plan X B (i+1)) → Plan X B j) (s : All α)
    (p : α → Plan X B i)
    (h : ∀ a, (loop a).answer D = s (fun x => (a x).answer D)) :
    (ctrl f loop p).answer D = vote f s (fun x => (p x).answer D) := by
  cases f <;> simp [ctrl,complement,invert_answer,h,vote,existsAt]

def allCells (D : Tape X l) (p : ↥X → Plan X B i) : Plan X B (i+1) :=
  .all D.listing.cells (fun j => p (D.cell j))

def quant (f : Fold) (p : RawIndex l → Plan X B i) (F : Book D) : Plan X B (i+4) :=
  ctrl f (raw F) p

theorem quant_answer (f : Fold) (p : RawIndex l → Plan X B i) (F : Book D) :
    (quant f p F).answer D = vote f (rawAll l) (fun x => (p x).answer D) := by
  apply ctrl_spec
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [raw_spec,raw_hit]

theorem row_answer {E : Tape (screen n) l} (hn : ∀ i, 1 ≤ n i)
    (F : Book E) (r : Reg (screen n) l) (f : Fold) (s : Source)
    (p : Ref (screen n) l → Plan (screen n) B i) :
    (ctrl f (rows F r s) p).answer E =
      vote f (rowsAll E r s) (fun x => (p x).answer E) :=
  ctrl_spec _ _ _ _ (fun a => Bool.eq_iff_iff.mpr (rows_answer hn F r s a))

end Grid.Physical
