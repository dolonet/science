import Grid.FetchLoops

/-! Mask and test instructions depend only on the register file,
the fixed formula, and the dimensions of the input. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

def testMask (D : Tape X l) (r : State X l) :
    {k : ℕ} → Arg X k → Mask → Node X l
  | _, x, .window => .flip (onWindow D (fun y => .flip (.leaf (.equal x.val y.val))))
  | _, x, .field i s => .flip (onField (get r i) s (fun y => .flip (.leaf (.equal x.val y.val))))
  | _, x, .union A C => eitherNode (testMask D r x A) (testMask D r x C)
  | _, x, .inter A C => .fork true (testMask D r x A) (testMask D r x C)
  | _, x, .minus A C => .fork true (testMask D r x A) (.flip (testMask D r x C))
  | _, x, .move A f => testMask D r (x.add (dir r f).neg) A

theorem mask_code (P : Port F) (r : State X l) (x : Arg X k) (A : Mask) :
    code P (testMask D r x A) = lower l (evaluate P r x A) := by
  induction A generalizing k <;> simp only [testMask,evaluate,onWindow,scanWindow,
    onField,field,each,eqArg,eitherNode,alt,code,lower, *]

def visitMask (D : Tape X l) (r : State X l) :
    (A : Mask) → (Arg X (arity A) → Node X l) → Node X l
  | .window,p => onWindow D p
  | .field j s,p => onField (get r j) s p
  | .union A C,p =>
    .fork true (visitMask D r A (fun x => p (x.raise (le_max_left _ _))))
      (visitMask D r C (fun x => p (x.raise (le_max_right _ _))))
  | .inter A C,p =>
    visitMask D r A (fun x => eitherNode (.flip (testMask D r x C)) (p x))
  | .minus A C,p => visitMask D r A (fun x => eitherNode (testMask D r x C) (p x))
  | .move A f,p => visitMask D r A (fun x => p (x.add (dir r f)))

theorem visit_code (P : Port F) (r : State X l) (A : Mask)
    (p : Arg X (arity A) → Node X l) (q : Arg X (arity A) → Plan X B i)
    (h : ∀ x, code P (p x) = lower l (q x)) :
    code P (visitMask D r A p) = lower l (walk P r A q) := by
  induction A generalizing i with
  | window | field _ _ => simp only [visitMask,walk,onWindow,onField,scanWindow,field,each,code,lower,h]
  | union A C a c =>
    rw [visitMask,walk,code,lower]
    congr 1
    · exact a _ _ (fun x => h _)
    · exact c _ _ (fun x => h _)
  | inter A C a _ | minus A C a _ =>
    rw [visitMask,walk]
    apply a
    intro x
    simp only [eitherNode,alt,code,lower,h,mask_code]
  | move A f a =>
    rw [visitMask,walk]
    exact a _ _ (fun x => h _)

def subsetMask (D : Tape X l) (r : State X l) (A C : Mask) :=
  visitMask D r A (fun x => testMask D r x C)

theorem subset_code (P : Port F) (r : State X l) (A C : Mask) :
    code P (subsetMask D r A C) = lower l (includeIn P r A C) :=
  visit_code _ _ _ _ _ (fun x => mask_code P r x C)

def ask (D : Tape X l) (r : State X l) : Scan.Test → Node X l
  | .yes => .leaf (.bit true)
  | .member A f => testMask D r (askPoint r f) A
  | .subset A C => subsetMask D r A C
  | .apart A C => visitMask D r A (fun x => .flip (testMask D r x C))
  | .nonempty A => .flip (visitMask D r A (fun _ => .leaf (.bit false)))
  | .narrow k => onList D r .proposed (fun u => .width u k)
  | .equal A C => .fork true (subsetMask D r A C) (subsetMask D r C A)

theorem ask_code (P : Port F) (r : State X l) (t : Scan.Test) :
    code P (ask D r t) = lower l (inspect P r t) := by
  cases t with
  | yes => rfl
  | member A f => exact mask_code P r _ A
  | subset A C => exact subset_code P r A C
  | apart A C =>
    rw [ask,inspect]
    apply visit_code
    intro x
    rw [code,mask_code,lower]
  | nonempty A =>
    rw [ask,inspect,code,lower]
    congr 1
    apply visit_code
    intro _; rfl
  | narrow k =>
    rw [ask,inspect]
    apply list_code
    intro u; rfl
  | equal A C => rw [ask,inspect,code,lower,subset_code,subset_code]

end Grid.Physical.Fetch
