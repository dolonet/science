import Grid.DispatchPlan

/-! Indexed instructions for the binary reader.
This permits direct checking of the resource bounds without a
second search for a point represented by an address. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

abbrev Code (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) := Tree (Op X l) B

def raw (P : Port F) (f : Fold) (p : RawIndex l → Code X l) : Code X l :=
  .many f D.listing.terms (fun t =>
    if h : validTerm P t = true then
      p ⟨t,(keep_eq F t).symm.trans ((valid_eq P t).symm.trans h)⟩
    else .leaf (.bit (ReaderStep.every f)))

def pairs (_P : Port F) (f : Fold) (p : Pair X → Code X l) : Code X l :=
  .many f D.listing.cells fun i => .many f D.listing.cells fun j => p (i,j)

def guard (f : Fold) (a : Plan X B 17) (p : Code X l) : Code X l :=
  match f with
  | .all => .fork false (.flip (lower l a)) p
  | .any => .fork true (lower l a) p

def rows (P : Port F) (r : State X l) (f : Fold) (s : Source)
    (p : Link X l → Code X l) : Code X l :=
  match s with
  | .input => raw P f (fun t => p (some (.inl t)))
  | .proposed => pairs P f (fun z =>
      guard f (allowedShift P r z) (p (some (.inr (r.a,r.b,z)))))

def compile (P : Port F) (b : Engine) (r : State X l) : Program → Code X l
  | .check t w => lower l (invert b.reverse (invert (!w) (inspect P r t)))
  | .both p q => .fork (!b.reverse) (compile P b r p) (compile P b r q)
  | .either p q => .fork b.reverse (compile P b r p) (compile P b r q)
  | .cells f p => .many (select b f) D.listing.cells
      (fun j => compile P b {r with x := some j} p)
  | .shifts f p => pairs P (select b f) (fun z => compile P b {r with z := some z} p)
  | .chooseA p => raw P (select b .any) (fun i => compile P b {r with a := some i} p)
  | .chooseB p => raw P (select b .any) (fun i => compile P b {r with b := some i} p)
  | .rows f s p => rows P r (select b f) s (fun t => compile P b {r with t := t} p)
  | .inner f s p => rows P r (select b f) s (fun t => compile P b {r with u := t} p)
  | .compare _ f => .leaf (.check r f)

theorem raw_eval (P : Port F) (b : Engine) (f : Fold) (p : RawIndex l → Code X l) :
    (raw P f p).eval (operation P b) = onRaw P f (fun t => (p t).eval (operation P b)) := by
  rw [raw,Tree.eval,onRaw,loop_eq]
  apply congrArg (fun g : Fin l.length → ReaderStep Bool => ReaderStep.loop f g l.length le_rfl)
  funext t
  split <;> rfl

theorem rows_eval (P : Port F) (b : Engine) (r : State X l)
    (f : Fold) (s : Source) (p : Link X l → Code X l) :
    (rows P r f s p).eval (operation P b) =
      onRows P r f s (fun t => (p t).eval (operation P b)) := by
  cases s with
  | input => rw [rows,raw_eval]; rfl
  | proposed =>
    have hg (a : Plan X B 17) (v : Code X l) :
        (guard f a v).eval (operation P b) = filterStep f (answer P a) (v.eval (operation P b)) := by
      cases f
      · rw [guard,Tree.eval,Tree.eval,lower_eval]; rfl
      · rw [guard,Tree.eval,lower_eval]; rfl
    simp only [rows,onRows,pairs,onPairs,Tree.eval,loop_eq,hg]

theorem compile_eval (P : Port F) (b : Engine) (r : State X l) (p : Program) :
    (compile P b r p).eval (operation P b) = runBits P b r p := by
  induction p generalizing r with
  | check _ _ => rw [compile,lower_eval,runBits]
  | both _ _ _ _ | either _ _ _ _ => simp only [compile,Tree.eval,runBits, *]
  | cells _ _ ih | shifts _ _ ih =>
    simp only [compile,Tree.eval,runBits,pairs,onPairs,loop_eq,ih]
  | chooseA _ ih | chooseB _ ih => simp only [compile,raw_eval,runBits,ih]
  | rows _ _ _ ih | inner _ _ _ ih => simp only [compile,rows_eval,runBits,ih]
  | compare _ _ => rfl

end Grid.Physical.Dispatch
