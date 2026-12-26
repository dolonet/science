import Grid.FiniteLowerEncoding
import Grid.GreedyRunStackCompose

/-! A finite-control block has local labels and typed exits. Sequential
blocks share the stacks. A back edge reconnects an exit to the entry,
without a dynamically allocated return address or a runtime closure. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)

instance : FiniteCode Symbol := ⟨4,⟨
  fun | .openTree => 0 | .closeTree => 1 | .zero => 2 | .one => 3,
  fun j => match j.val with | 0 => .openTree | 1 => .closeTree | 2 => .zero | _ => .one,
  by intro s; cases s <;> rfl,
  by intro j; fin_cases j <;> rfl⟩⟩

abbrev Memory (k : ℕ) := Fin k → List Symbol

structure Ports (k : ℕ) where
  input : Head
  stack : Memory k
  output : List Bool

structure Block (k : ℕ) (E : Type) where
  Label : Type
  labels : FiniteCode Label
  entry : Label
  next : Label → Mark → Op (Label ⊕ E) Symbol k

namespace Block
variable {k : ℕ} {A B C : Type}

instance (P : Block k A) : FiniteCode P.Label := P.labels

def machine (P : Block k A) : GreedyRun.Stacks.Machine (P.Label ⊕ A) Symbol k where
  start := .inl P.entry
  halt := fun s => match s with | .inl _ => false | .inr _ => true
  command := fun s m => match s with | .inl l => P.next l m | .inr e => .act (.inr e) .stay none

def state {L : Type} (q : L) (s : Ports k) : State L Symbol k := ⟨q,s.input,s.stack,s.output⟩

def Run (P : Block k A) (n : ℕ) (u : Ports k) (e : A) (v : Ports k) : Prop :=
  Trace P.machine n (state (.inl P.entry) u) (state (.inr e) v)

def atom (next : Mark → Op A Symbol k) : Block k A :=
  ⟨Unit,inferInstance,(),fun _ i => (next i).map Sum.inr⟩

def pure (x : A) : Block k A := atom (fun _ => .act x .stay none)
def push (i : Fin k) (x : Symbol) : Block k Unit := atom (fun _ => .push i x ())
def pop (i : Fin k) : Block k (Option Symbol) := atom (fun _ => .pop i id)
def inspect : Block k Mark := atom (fun v => .act v .stay none)
def move (mv : Move) : Block k Unit := atom (fun _ => .act () mv none)
def emit (b : Bool) : Block k Unit := atom (fun _ => .act () .stay (some b))

theorem pure_run (x : A) (s : Ports k) : (pure x).Run 1 s x s := by
  cases s
  exact Trace.single rfl

theorem push_run (i : Fin k) (x : Symbol) (s : Ports k) :
    (push i x).Run 1 s () { s with stack := Function.update s.stack i (x::s.stack i) } :=
  Trace.single rfl

theorem pop_run (i : Fin k) (s : Ports k) :
    (pop i).Run 1 s (s.stack i).head? { s with stack := Function.update s.stack i (s.stack i).tail } :=
  Trace.single rfl

theorem inspect_run (s : Ports k) : (inspect (k:=k)).Run 1 s s.input.cell s := by
  cases s
  exact Trace.single rfl

theorem move_run (mv : Move) (s : Ports k) :
    (move mv).Run 1 s () { s with input := s.input.move mv } := Trace.single rfl

theorem emit_run (b : Bool) (s : Ports k) :
    (emit b).Run 1 s () { s with output := b::s.output } := Trace.single rfl

def result (P : Block k A) (f : A → B) : Block k B :=
  ⟨P.Label,P.labels,P.entry,fun q v => (P.next q v).map (Sum.map id f)⟩

theorem result_run (P : Block k A) (f : A → B) {n : ℕ} {u v : Ports k} {a : A}
    (h : P.Run n u a v) : (P.result f).Run n u (f a) v := by
  exact h.map (P.result f).machine (Sum.map id f) (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)

def sequence (P : Block k A) (Q : Block k B) : Block k B :=
  ⟨P.Label ⊕ Q.Label,inferInstance,.inl P.entry,fun l v => match l with
    | .inl a => (P.next a v).map (fun | .inl q => .inl (.inl q) | .inr _ => .inl (.inr Q.entry))
    | .inr b => (Q.next b v).map (fun | .inl q => .inl (.inr q) | .inr o => .inr o)⟩

theorem sequence_run (P : Block k A) (Q : Block k B) {n m : ℕ} {u v w : Ports k}
    {a : A} {b : B} (h : P.Run n u a v) (g : Q.Run m v b w) :
    (P.sequence Q).Run (n+m) u b w := by
  let f : P.Label ⊕ A → (P.sequence Q).Label ⊕ B
    | .inl q => .inl (.inl q)
    | .inr _ => .inl (.inr Q.entry)
  let f' : Q.Label ⊕ B → (P.sequence Q).Label ⊕ B
    | .inl q => .inl (.inr q)
    | .inr b => .inr b
  have H := h.map (P.sequence Q).machine f (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  have G := g.map (P.sequence Q).machine f' (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  exact H.append G

def branch (P : Block k (A ⊕ B)) (Q : Block k C) (R : Block k C) : Block k C :=
  ⟨P.Label ⊕ (Q.Label ⊕ R.Label),inferInstance,.inl P.entry,fun l v => match l with
    | .inl a => (P.next a v).map (fun
      | .inl q => .inl (.inl q)
      | .inr (.inl _) => .inl (.inr (.inl Q.entry))
      | .inr (.inr _) => .inl (.inr (.inr R.entry)))
    | .inr (.inl b) => (Q.next b v).map (fun | .inl q => .inl (.inr (.inl q)) | .inr o => .inr o)
    | .inr (.inr b) => (R.next b v).map (fun | .inl q => .inl (.inr (.inr q)) | .inr o => .inr o)⟩

private def branchSource (P : Block k (A ⊕ B)) (Q R : Block k C) :
    P.Label ⊕ (A ⊕ B) → (P.branch Q R).Label ⊕ C
  | .inl q => .inl (.inl q)
  | .inr (.inl _) => .inl (.inr (.inl Q.entry))
  | .inr (.inr _) => .inl (.inr (.inr R.entry))

theorem branch_left (P : Block k (A ⊕ B)) (Q R : Block k C) {n m : ℕ} {u v w : Ports k}
    {a : A} {c : C} (h : P.Run n u (.inl a) v) (g : Q.Run m v c w) :
    (P.branch Q R).Run (n+m) u c w := by
  let f' : Q.Label ⊕ C → (P.branch Q R).Label ⊕ C
    | .inl q => .inl (.inr (.inl q))
    | .inr c => .inr c
  have H := h.map (P.branch Q R).machine (branchSource P Q R) (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  have G := g.map (P.branch Q R).machine f' (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  exact H.append G

theorem branch_right (P : Block k (A ⊕ B)) (Q R : Block k C) {n m : ℕ} {u v w : Ports k}
    {b : B} {c : C} (h : P.Run n u (.inr b) v) (g : R.Run m v c w) :
    (P.branch Q R).Run (n+m) u c w := by
  let f' : R.Label ⊕ C → (P.branch Q R).Label ⊕ C
    | .inl q => .inl (.inr (.inr q))
    | .inr c => .inr c
  have H := h.map (P.branch Q R).machine (branchSource P Q R) (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  have G := g.map (P.branch Q R).machine f' (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  exact H.append G

def cycle (P : Block k (Option A)) : Block k A :=
  ⟨P.Label,P.labels,P.entry,fun q v => (P.next q v).map (fun
    | .inl c => .inl c
    | .inr none => .inl P.entry
    | .inr (some a) => .inr a)⟩

private def cycleSource (P : Block k (Option A)) : P.Label ⊕ Option A → P.cycle.Label ⊕ A
  | .inl c => .inl c
  | .inr none => .inl P.entry
  | .inr (some a) => .inr a

theorem cycle_stop (P : Block k (Option A)) {n : ℕ} {u v : Ports k} {a : A}
    (h : P.Run n u (some a) v) : P.cycle.Run n u a v :=
  h.map P.cycle.machine (cycleSource P) (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)

theorem cycle_more (P : Block k (Option A)) {n m : ℕ} {u v w : Ports k} {a : A}
    (h : P.Run n u none v) (g : P.cycle.Run m v a w) : P.cycle.Run (n+m) u a w := by
  have H := h.map P.cycle.machine (cycleSource P) (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)
  exact H.append g

end Block

end Grid.FiniteLower
