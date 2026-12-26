import Grid.ClosedTape

/-! A closed structured language with no input-dependent program text.
Tests inspect the current cells; an output bit is an event and never
enters the store. Loops reuse the same command. -/
namespace Grid.Closed

inductive Head (r : ℕ)
  | input
  | work (slot : Fin r)
  deriving DecidableEq, Repr

def Head.get (s : Store r) : Head r → Tape
  | .input => s.source
  | .work i => s.work i

inductive Test (r : ℕ)
  | first (head : Head r)
  | endmark (head : Head r)
  | bit (head : Head r)
  | not (test : Test r)
  | and (first second : Test r)
  deriving Repr

namespace Test

def eval (s : Store r) : Test r → Bool
  | .first h => (h.get s).first
  | .endmark h => (h.get s).endmark
  | .bit h => (h.get s).bit
  | .not a => !(a.eval s)
  | .and a b => a.eval s && b.eval s

end Test

inductive Side
  | left | right
  deriving DecidableEq, Repr

def Side.move (t : Tape) : Side → Tape
  | .left => t.leftStep
  | .right => t.rightStep

@[simp] theorem Side.move_size (t : Tape) (d : Side) : (d.move t).size = t.size := by
  cases d <;> simp [move]

@[simp] theorem Side.move_bits (t : Tape) (d : Side) : (d.move t).bits = t.bits := by
  cases d <;> simp [move]

inductive Atom (r : ℕ)
  | move (head : Head r) (direction : Side)
  | put (slot : Fin r) (value : Bool)
  | extend (slot : Fin r)
  | emit (value : Bool)
  deriving Repr

namespace Atom

def next (s : Store r) : Atom r → Store r
  | .move .input d => {s with source := d.move s.source}
  | .move (.work i) d => s.replace i (d.move (s.work i))
  | .put i b => s.replace i ((s.work i).put b)
  | .extend i => s.replace i (s.work i).extend
  | .emit _ => s

def output : Atom r → List Bool
  | .emit b => [b]
  | _ => []

def noExtend : Atom r → Bool
  | .extend _ => false
  | _ => true

@[simp] theorem next_source (s : Store r) (a : Atom r) : (a.next s).source.bits = s.source.bits := by
  cases a with
  | move h d => cases h <;> simp [next,Store.replace]
  | put => rfl
  | extend => rfl
  | emit => rfl

theorem next_size (s : Store r) (a : Atom r) (h : a.noExtend = true) (i : Fin r) :
    ((a.next s).work i).size = (s.work i).size := by
  cases a with
  | move l d =>
    cases l with
    | input => rfl
    | work j =>
      by_cases he : i = j
      · subst j; simp [next]
      · rw [next,Store.work_replace_other _ _ _ _ he]
  | put j b =>
    by_cases he : i = j
    · subst j; simp [next]
    · rw [next,Store.work_replace_other _ _ _ _ he]
  | extend => cases h
  | emit => rfl

end Atom

inductive Code (r : ℕ)
  | skip
  | atom (op : Atom r)
  | seq (first second : Code r)
  | branch (test : Test r) (yes no : Code r)
  | repeatWhile (test : Test r) (body : Code r)
  deriving Repr

namespace Code

infixr:55 " ≫ₛ " => Code.seq

def noExtend : Code r → Bool
  | .skip => true
  | .atom a => a.noExtend
  | .seq p q => p.noExtend && q.noExtend
  | .branch _ p q => p.noExtend && q.noExtend
  | .repeatWhile _ p => p.noExtend

/-- The termination relation forgets the receiver and records exactly the
bits emitted by the run, in order. -/
inductive Eval : Code r → Store r → List Bool → Store r → Prop
  | skip (s) : Eval .skip s [] s
  | atom (a) (s) : Eval (.atom a) s a.output (a.next s)
  | seq {p q s t u x y} : Eval p s x t → Eval q t y u → Eval (p ≫ₛ q) s (x++y) u
  | yes {b p q s t x} : b.eval s = true → Eval p s x t → Eval (.branch b p q) s x t
  | no {b p q s t x} : b.eval s = false → Eval q s x t → Eval (.branch b p q) s x t
  | stop {b p s} : b.eval s = false → Eval (.repeatWhile b p) s [] s
  | again {b p s t u x y} : b.eval s = true → Eval p s x t → Eval (.repeatWhile b p) t y u →
      Eval (.repeatWhile b p) s (x++y) u

theorem Eval.source {p : Code r} {s t x} (h : Eval p s x t) : t.source.bits = s.source.bits := by
  induction h with
  | skip => rfl
  | atom => apply Atom.next_source
  | seq _ _ h₁ h₂ | again _ _ _ h₁ h₂ => exact h₂.trans h₁
  | yes _ _ h₁ | no _ _ h₁ => exact h₁
  | stop => rfl

theorem Eval.size {p : Code r} {s t x} (h : Eval p s x t) (hn : p.noExtend = true) (i : Fin r) :
    (t.work i).size = (s.work i).size := by
  induction h with
  | skip => rfl
  | atom => exact Atom.next_size _ _ hn _
  | seq _ _ h₁ h₂ =>
    rw [noExtend,Bool.and_eq_true] at hn
    exact (h₂ hn.2).trans (h₁ hn.1)
  | yes _ _ h₁ =>
    rw [noExtend,Bool.and_eq_true] at hn
    exact h₁ hn.1
  | no _ _ h₁ =>
    rw [noExtend,Bool.and_eq_true] at hn
    exact h₁ hn.2
  | stop => rfl
  | again _ _ _ h₁ h₂ => exact (h₂ hn).trans (h₁ hn)

/-- Fuel is only used to observe finite fragments in Lean. The finite
control execution in `ClosedMachine` has no fuel cell. -/
def run : ℕ → Code r → Store r → Option (List Bool × Store r)
  | 0,_,_ => none
  | _+1,.skip,s => some ([],s)
  | _+1,.atom a,s => some (a.output,a.next s)
  | k+1,.seq p q,s => do
    let (a,t) ← run k p s
    let (b,u) ← run k q t
    return (a++b,u)
  | k+1,.branch b p q,s => run k (if b.eval s then p else q) s
  | k+1,.repeatWhile b p,s =>
    if b.eval s then do
      let (a,t) ← run k p s
      let (b,u) ← run k (.repeatWhile b p) t
      return (a++b,u)
    else some ([],s)

end Code
end Grid.Closed
