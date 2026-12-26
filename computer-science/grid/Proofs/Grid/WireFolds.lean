import Grid.WireSweep

/-! Term and translation folds in the bit reader. The callback sees an
index pair, never a pair of full points. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

variable {α : Type}

def onRaw (P : Port F) (f : Fold) (p : RawIndex l → ReaderStep α) : ReaderStep α :=
  loop f (fun t =>
    if h : validTerm P t = true then
      p ⟨t,(keep_eq F t).symm.trans ((valid_eq P t).symm.trans h)⟩
    else ReaderStep.bit (ReaderStep.every f))

theorem onRaw_eq (P : Port F) (b : Engine) (f : Fold)
    (p : RawIndex l → ReaderStep (Letter X b)) (q : RawIndex l → Flow X l i)
    (h : ∀ t, p t = (q t).scan F b) :
    onRaw P f p = (Flow.indices F f q).scan F b := by
  rw [onRaw,loop_eq,Flow.indices,Flow.scan]
  apply congrArg (fun g : Fin l.length → ReaderStep (Letter X b) => ReaderStep.loop f g l.length le_rfl)
  funext t
  by_cases hh : keep F t = true <;>
    simp [valid_eq P t,hh,h,Flow.scan,bit_answer]

def onPairs (X : Finset (Point (Fin d))) (f : Fold) (p : Pair X → ReaderStep α) :=
  loop f (fun i => loop f (fun j => p (i,j)))

theorem onPairs_eq (F : Book D) (b : Engine) (f : Fold)
    (p : Pair X → ReaderStep (Letter X b)) (q : Offset X → Flow X l i)
    (h : ∀ z, p z = (q (interpret D z)).scan F b) :
    onPairs X f p = (Flow.offsets D f q).scan F b := by
  simp only [onPairs,loop_eq,Flow.offsets,Flow.scan,h,interpret]

def filterStep (f : Fold) (x : Bool) (p : ReaderStep α) :=
  match f with
  | .all => ReaderStep.join false (ReaderStep.bit (!x)) p
  | .any => ReaderStep.join true (ReaderStep.bit x) p

def onRows (P : Port F) (r : State X l) (f : Fold) (s : Source)
    (p : Link X l → ReaderStep α) :=
  match s with
  | .input => onRaw P f (fun t => p (some (.inl t)))
  | .proposed => onPairs X f (fun z =>
      filterStep f (answer P (allowedShift P r z)) (p (some (.inr (r.a,r.b,z)))))

theorem onRows_eq (P : Port F) (r : State X l) (b : Engine) (f : Fold) (s : Source)
    (p : Link X l → ReaderStep (Letter X b)) (q : Ref X l → Flow X l i)
    (h : ∀ u, p u = (q (view D u)).scan F b) :
    onRows P r f s p = (Flow.items F (restore D r) f s q).scan F b := by
  cases s with
  | input =>
    rw [onRows,Flow.items,Flow.scan]
    exact onRaw_eq P b f _ _ (fun t => h (some (.inl t)))
  | proposed =>
    rw [onRows,Flow.items]
    apply onPairs_eq
    intro z
    cases f <;> simp only [h,answer_eq,shift_eq,filterStep,Flow.selectIf,Flow.scan] <;> rfl

end Grid.Physical.Wire
