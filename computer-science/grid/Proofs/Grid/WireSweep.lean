import Grid.WireHorn

/-! A loop consumes a suffix and carries one Boolean. Evaluating a new
iteration needs no stack frame for any preceding iteration. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

variable {α : Type} {m : ℕ}

def sweep (f : Fold) (p : Fin m → ReaderStep α) :
    (i : ℕ) → i ≤ m → Bool → ReaderStep α
  | 0, _, x, s => (x,s)
  | j+1,h,x,s =>
    let t := p ⟨j,h⟩ s
    sweep f p j (Nat.le_of_succ_le h) (combine (ReaderStep.every f) x t.1) t.2

theorem neutral (f : Fold) (x : Bool) :
    combine (ReaderStep.every f) (ReaderStep.every f) x = x ∧
    combine (ReaderStep.every f) x (ReaderStep.every f) = x := by
  cases f <;> cases x <;> decide

theorem associative (w x y z : Bool) :
    combine w (combine w x y) z = combine w x (combine w y z) := by
  cases w <;> cases x <;> cases y <;> cases z <;> decide

theorem sweep_eq (f : Fold) (p : Fin m → ReaderStep α) (j : ℕ) (h : j ≤ m) (x : Bool)
    (s : List α) :
    sweep f p j h x s =
      (combine (ReaderStep.every f) x (ReaderStep.loop f p j h s).1,
        (ReaderStep.loop f p j h s).2) := by
  induction j generalizing x s with
  | zero => simp only [sweep,ReaderStep.loop,ReaderStep.bit,(neutral f x).2]
  | succ j ih =>
    rw [sweep,ReaderStep.loop,ih]
    simp only [ReaderStep.join,associative]

def loop (f : Fold) (p : Fin m → ReaderStep α) :=
  sweep f p m le_rfl (ReaderStep.every f)

theorem loop_eq (f : Fold) (p : Fin m → ReaderStep α) :
    loop f p = ReaderStep.loop f p m le_rfl := by
  funext s
  rw [loop,sweep_eq,(neutral f _).1]

def ask (P : Port F) (r : State X l) (f : Family) :
    (b : Engine) → ReaderStep (Letter X b)
  | .plain => ReaderStep.bit false
  | .horn k => ReaderStep.bit (!horn P r f k)
  | .path => pathBlock (path P r f)
  | .counterexample => checkImage P r f

theorem ask_eq (P : Port F) (r : State X l) (f : Family) (b : Engine) :
    ask P r f b = request F (restore D r) f b := by
  cases b <;> simp only [ask,request,horn_eq,path_eq,image_eq]

end Grid.Physical.Wire
