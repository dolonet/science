import Grid.SignedCriteria
import Grid.SignedMonoInvariant
import Grid.SuccinctCostFigure

/-! A fixed scan program over a read-only list of cells and a read-only
list of terms. The two candidate indices refer only to input rows. A
temporary term can also refer to the current placement of that candidate.
Two cells suffice to name each displacement. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost Signed
open Isolation (Term)

inductive Slot | a | b | t | u deriving DecidableEq
inductive Side | pos | neg
inductive Mask
  | window
  | field (i : Slot) (s : Side)
  | union (A B : Mask)
  | inter (A B : Mask)
  | minus (A B : Mask)
  | move (A : Mask) (forward : Bool)

inductive Source | input | proposed
inductive Test
  | yes
  | member (A : Mask) (translated : Bool)
  | subset (A B : Mask)
  | apart (A B : Mask)
  | nonempty (A : Mask)
  | narrow (k : Case)
  | equal (A B : Mask)

inductive Fold | all | any
inductive Family | original | translated | proposed
inductive Program
  | check (test : Test) (want : Bool)
  | both (p q : Program)
  | either (p q : Program)
  | cells (f : Fold) (p : Program)
  | shifts (f : Fold) (p : Program)
  | chooseA (p : Program)
  | chooseB (p : Program)
  | rows (f : Fold) (s : Source) (p : Program)
  | inner (f : Fold) (s : Source) (p : Program)
  | compare (k : Case) (family : Family)

structure State (G : Type) where
  X : Finset G
  D : Finset (Term G)
  i : Slot → Term G
  x : G
  z : G

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def init (X : Finset G) (D : Finset (Term G)) : State G :=
  ⟨X,D,fun _ => ⟨∅,∅⟩,0,0⟩

def State.put (e : State G) (j : Slot) (u : Term G) :=
  {e with i := fun i => if i = j then u else e.i i}

def State.A (e : State G) := (e.i .a).pos
def State.B (e : State G) := (e.i .b).neg
def State.proposal (e : State G) := terms e.A e.B (starts e.X e.D e.A e.B)

def Source.eval (e : State G) : Source → Finset (Term G)
  | .input => e.D
  | .proposed => e.proposal

def Mask.eval (e : State G) : Mask → Finset G
  | .window => e.X
  | .field i .pos => (e.i i).pos
  | .field i .neg => (e.i i).neg
  | .union A B => eval e A ∪ eval e B
  | .inter A B => eval e A ∩ eval e B
  | .minus A B => eval e A \ eval e B
  | .move A f => shift (eval e A) (if f then e.z else -e.z)

def Test.eval (e : State G) : Test → Prop
  | .yes => True
  | .member A f => (if f then e.x+e.z else e.x) ∈ A.eval e
  | .subset A B => A.eval e ⊆ B.eval e
  | .apart A B => Disjoint (A.eval e) (B.eval e)
  | .nonempty A => (A.eval e).Nonempty
  | .narrow k => k.width e.proposal
  | .equal A B => A.eval e = B.eval e

def Fold.eval {α : Type} (f : Fold) (s : Finset α) (P : α → Prop) : Prop :=
  match f with
  | .all => ∀ x ∈ s, P x
  | .any => ∃ x ∈ s, P x

def Family.eval (e : State G) : Family → Finset G × Finset (Term G)
  | .original => (e.X,e.D)
  | .translated => (e.X ∩ shift e.X (-e.z),moved e.D e.z)
  | .proposed => (e.X,e.proposal)

def Program.accept (e : State G) : Program → Prop
  | .check t b => if b then t.eval e else ¬t.eval e
  | .both p q => accept e p ∧ accept e q
  | .either p q => accept e p ∨ accept e q
  | .cells f p => f.eval e.X (fun x => accept {e with x := x} p)
  | .shifts f p => f.eval (displacements e.X) (fun z => accept {e with z := z} p)
  | .chooseA p => ∃ a ∈ e.D, accept (e.put .a a) p
  | .chooseB p => ∃ b ∈ e.D, accept (e.put .b b) p
  | .rows f s p => f.eval (s.eval e) (fun t => accept (e.put .t t) p)
  | .inner f s p => f.eval (s.eval e) (fun t => accept (e.put .u t) p)
  | .compare k family =>
    let (X,C) := family.eval e
    k.refute X (force (e.i .t) ∪ C)

end Grid.Scan
