import NandNetwork
import RawCircuit
import Mathlib.Tactic.FinCases

namespace Andreev.Network

open DG285.Gates (nand)
open DG285.Grid (Node predecessor compute)

namespace Native

open RawCircuit (eval accepted)

abbrev Slot := Fin 3 × Fin 4
abbrev Gate (s : ℕ) := Fin s × Slot
abbrev Wire (n s : ℕ) := Bool ⊕ Fin n ⊕ Gate s

def wire (j : Fin s) (m : Fin 3) (k : Fin 4) : Wire n s :=
  .inr (.inr (j, m, k))

abbrev result (j : Fin s) : Wire n s := wire j 2 3
abbrev input (i : Fin n) : Wire n s := .inr (.inl i)

structure Mux (α : Type) where
  select : α
  low : α
  high : α

def Mux.map (f : α → β) (p : Mux α) : Mux β :=
  ⟨f p.select, f p.low, f p.high⟩

def muxLeft (u : Fin 4 → α) (p : Mux α) (k : Fin 4) : α :=
  match k.val with
  | 0 => p.select
  | 1 => u 0
  | 2 => p.select
  | _ => u 1

def muxRight (u : Fin 4 → α) (p : Mux α) (k : Fin 4) : α :=
  match k.val with
  | 0 => p.select
  | 1 => p.low
  | 2 => p.high
  | _ => u 2

private theorem map_muxLeft (f : α → β) (u : Fin 4 → α) (p : Mux α) (k : Fin 4) :
    f (muxLeft u p k) = muxLeft (f ∘ u) (p.map f) k := by
  fin_cases k <;> rfl

private theorem map_muxRight (f : α → β) (u : Fin 4 → α) (p : Mux α) (k : Fin 4) :
    f (muxRight u p k) = muxRight (f ∘ u) (p.map f) k := by
  fin_cases k <;> rfl

def muxEval (p : Mux Bool) (k : Fin 4) : Bool :=
  let neg := nand p.select p.select
  let low := nand neg p.low
  let high := nand p.select p.high
  match k.val with
  | 0 => neg
  | 1 => low
  | 2 => high
  | _ => nand low high

private theorem muxEval_step (p : Mux Bool) (k : Fin 4) :
    muxEval p k = nand (muxLeft (muxEval p) p k) (muxRight (muxEval p) p k) := by
  fin_cases k <;> rfl

private theorem muxEval_last (p : Mux Bool) :
    muxEval p 3 = if p.select then p.high else p.low := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem muxEval_eq (u : Fin 4 → Bool) (p : Mux Bool)
    (h : ∀ k, u k = nand (muxLeft u p k) (muxRight u p k)) : u = muxEval p := by
  have h0 : u 0 = muxEval p 0 := h 0
  have h1 : u 1 = muxEval p 1 := by
    have step : u 1 = nand (u 0) p.low := h 1
    rw [step, h0]
    rfl
  have h2 : u 2 = muxEval p 2 := h 2
  have h3 : u 3 = muxEval p 3 := by
    have step : u 3 = nand (u 1) (u 2) := h 3
    rw [step, h1, h2]
    rfl
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

structure Ports (α : Type) where
  left : α
  right : α
  table : Bool → Bool → α

def Ports.map (f : α → β) (p : Ports α) : Ports β :=
  ⟨f p.left, f p.right, fun a b => f (p.table a b)⟩

def nodePorts (u : Node n j) (const : Bool → α) (inp : Fin n → α)
    (prev : Fin j → α) : Ports α :=
  match u with
  | .input i => ⟨const false, const false, fun _ _ => inp i⟩
  | .constant b => ⟨const false, const false, fun _ _ => const b⟩
  | .unary i f => ⟨prev i, const false, fun a _ => const (f a)⟩
  | .binary i k f => ⟨prev i, prev k, fun a b => const (f a b)⟩

private theorem map_nodePorts (u : Node n j) (const : Bool → α) (inp : Fin n → α)
    (prev : Fin j → α) (f : α → β) :
    (nodePorts u const inp prev).map f = nodePorts u (f ∘ const) (f ∘ inp) (f ∘ prev) := by
  cases u <;> rfl

def blockPins (w : Fin 3 → Fin 4 → α) (p : Ports α) (m : Fin 3) : Mux α :=
  match m.val with
  | 0 => ⟨p.right, p.table false false, p.table false true⟩
  | 1 => ⟨p.right, p.table true false, p.table true true⟩
  | _ => ⟨p.left, w 0 3, w 1 3⟩

private theorem map_blockPins (w : Fin 3 → Fin 4 → α) (p : Ports α) (m : Fin 3)
    (f : α → β) :
    (blockPins w p m).map f = blockPins (fun m k => f (w m k)) (p.map f) m := by
  fin_cases m <;> rfl

def lowPins (p : Ports Bool) : Mux Bool :=
  ⟨p.right, p.table false false, p.table false true⟩

def highPins (p : Ports Bool) : Mux Bool :=
  ⟨p.right, p.table true false, p.table true true⟩

def blockEval (p : Ports Bool) (m : Fin 3) : Fin 4 → Bool :=
  match m.val with
  | 0 => muxEval (lowPins p)
  | 1 => muxEval (highPins p)
  | _ => muxEval ⟨p.left, muxEval (lowPins p) 3, muxEval (highPins p) 3⟩

private theorem blockEval_step (p : Ports Bool) (m : Fin 3) (k : Fin 4) :
    blockEval p m k = nand (muxLeft (blockEval p m) (blockPins (blockEval p) p m) k)
      (muxRight (blockEval p m) (blockPins (blockEval p) p m) k) := by
  fin_cases m <;> exact muxEval_step _ k

private theorem blockEval_eq (p : Ports Bool) (u : Fin 3 → Fin 4 → Bool)
    (h : ∀ m k, u m k =
      nand (muxLeft (u m) (blockPins u p m) k) (muxRight (u m) (blockPins u p m) k)) :
    u = blockEval p := by
  have low : u 0 = blockEval p 0 := muxEval_eq _ _ (h 0)
  have high : u 1 = blockEval p 1 := muxEval_eq _ _ (h 1)
  have last : u 2 = blockEval p 2 := by
    have step := muxEval_eq _ _ (h 2)
    change u 2 = muxEval ⟨p.left, u 0 3, u 1 3⟩ at step
    rw [low, high] at step
    exact step
  funext m
  fin_cases m
  · exact low
  · exact high
  · exact last

private theorem blockEval_last (p : Ports Bool) :
    blockEval p 2 3 = p.table p.left p.right := by
  change muxEval ⟨p.left, muxEval (lowPins p) 3, muxEval (highPins p) 3⟩ 3 = _
  simp only [muxEval_last, lowPins, highPins]
  rcases p with ⟨a, b, table⟩
  cases a <;> cases b <;> rfl

private theorem nodeEval_last (u : Node n j) (b : Fin n → Bool) (prev : Fin j → Bool) :
    blockEval (nodePorts u id b prev) 2 3 = compute u b prev := by
  rw [blockEval_last]
  cases u <;> rfl

def netPorts (c : RawCircuit n s) (j : Fin s) : Ports (Wire n s) :=
  nodePorts (c.node j) Sum.inl input (fun i => result (predecessor j i))

/-- Each circuit node uses two multiplexers for the rows of its truth table
and one to select the row. Each multiplexer uses four NAND gates. -/
def compile (c : RawCircuit n s) : Net (Wire n s) (Gate s) (Fin n) where
  left := fun (j, m, k) => muxLeft (wire j m) (blockPins (wire j) (netPorts c j) m) k
  right := fun (j, m, k) => muxRight (wire j m) (blockPins (wire j) (netPorts c j) m) k
  dest := fun (j, m, k) => wire j m k
  input := input
  allowed
    | .inl a, b => b = a
    | .inr (.inl _), _ => True
    | .inr (.inr (j, m, k)), b => (j = c.output → m = 2 → k = 3 → b = true)

def read (x : Wire n s → Bool) (i : Fin n) : Bool := x (input i)

private theorem local_eq (c : RawCircuit n s) (x : Wire n s → Bool)
    (h : (compile c).Valid x) (j : Fin s) :
    (fun m k => x (wire j m k)) = blockEval ((netPorts c j).map x) := by
  apply blockEval_eq
  intro m k
  have step := h.2 (j, m, k)
  change x (wire j m k) =
    nand (x (muxLeft (wire j m) (blockPins (wire j) (netPorts c j) m) k))
      (x (muxRight (wire j m) (blockPins (wire j) (netPorts c j) m) k)) at step
  rwa [map_muxLeft x, map_muxRight x, map_blockPins] at step

private theorem result_eq (c : RawCircuit n s) (x : Wire n s → Bool)
    (h : (compile c).Valid x) (j : Fin s) :
    x (result j) = eval c (read x) j := by
  have step := congrFun (congrFun (local_eq c x h j) 2) 3
  change x (result j) = blockEval ((netPorts c j).map x) 2 3 at step
  have hc : x ∘ Sum.inl = id := funext (fun b => h.1 (.inl b))
  have hp : (x ∘ fun p : Fin j.val => result (predecessor j p)) =
      (fun p => eval c (read x) (predecessor j p)) :=
    funext (fun p => result_eq c x h (predecessor j p))
  rw [netPorts, map_nodePorts, hc, hp, nodeEval_last] at step
  rw [eval]
  exact step
termination_by j.val
decreasing_by exact p.isLt

def assignment (c : RawCircuit n s) (b : Fin n → Bool) : Wire n s → Bool
  | .inl a => a
  | .inr (.inl i) => b i
  | .inr (.inr (j, m, k)) =>
    blockEval (nodePorts (c.node j) id b (fun p => eval c b (predecessor j p))) m k

private theorem assignment_result (c : RawCircuit n s) (b : Fin n → Bool) (j : Fin s) :
    assignment c b (result j) = eval c b j := by
  change blockEval (nodePorts (c.node j) id b (fun p => eval c b (predecessor j p))) 2 3 = _
  rw [nodeEval_last, eval]

private theorem assignment_valid (c : RawCircuit n s) (b : Fin n → Bool)
    (hb : accepted c b) : (compile c).Valid (assignment c b) := by
  constructor
  · rintro (a | _ | ⟨j, m, k⟩)
    · rfl
    · trivial
    · change j = c.output → m = 2 → k = 3 → _
      rintro rfl rfl rfl
      exact (assignment_result c b c.output).trans hb
  · rintro ⟨j, m, k⟩
    change assignment c b (wire j m k) =
      nand (assignment c b (muxLeft (wire j m) (blockPins (wire j) (netPorts c j) m) k))
        (assignment c b (muxRight (wire j m) (blockPins (wire j) (netPorts c j) m) k))
    have hp : ((assignment c b) ∘ fun p : Fin j.val => result (predecessor j p)) =
        (fun p => eval c b (predecessor j p)) :=
      funext (fun p => assignment_result c b (predecessor j p))
    rw [map_muxLeft (assignment c b), map_muxRight (assignment c b), map_blockPins,
      netPorts, map_nodePorts, hp]
    exact blockEval_step _ m k

private theorem read_accepted (c : RawCircuit n s) (x : Wire n s → Bool)
    (h : (compile c).Valid x) : accepted c (read x) :=
  (result_eq c x h c.output).symm.trans (h.1 (result c.output) rfl rfl rfl)

private theorem assignment_read (c : RawCircuit n s) (x : Wire n s → Bool)
    (h : (compile c).Valid x) : assignment c (read x) = x := by
  funext w
  rcases w with a | i | ⟨j, m, k⟩
  · exact (h.1 (.inl a)).symm
  · rfl
  · have step := congrFun (congrFun (local_eq c x h j) m) k
    have hc : x ∘ Sum.inl = id := funext (fun b => h.1 (.inl b))
    have hp : (x ∘ fun p : Fin j.val => result (predecessor j p)) =
        (fun p => eval c (read x) (predecessor j p)) :=
      funext (fun p => result_eq c x h (predecessor j p))
    rw [netPorts, map_nodePorts, hc, hp] at step
    exact step.symm

def evaluationEquiv (c : RawCircuit n s) :
    {x // (compile c).Valid x} ≃ {b // accepted c b} where
  toFun x := ⟨read x.val, read_accepted c x.val x.property⟩
  invFun b := ⟨assignment c b.val, assignment_valid c b.val b.property⟩
  left_inv x := Subtype.ext (assignment_read c x.val x.property)
  right_inv _ := Subtype.ext rfl

/-- All input wires and NAND gates fit within the linear network budget. -/
theorem compile_size (c : RawCircuit n s) :
    Fintype.card (Wire n s) + Fintype.card (Gate s) ≤ 100 * (s + 1) := by
  have hinj : Function.Injective c.input := by
    intro i j h
    have hi := c.input_node i
    rw [h, c.input_node j] at hi
    cases hi
    rfl
  have hns := Fintype.card_le_of_injective c.input hinj
  simp at hns
  simp [Wire, Gate, Slot]
  omega

end Native

/-- Forget the column that is only needed for the grid encoding. -/
def forgetColumn (c : DG285.Grid.Circuit n s) : RawCircuit n s where
  node := c.node
  input := c.input
  input_node := c.input_node
  node_input := c.node_input
  output := c.output

theorem forgetColumn_eval (c : DG285.Grid.Circuit n s) (b : Fin n → Bool) (j : Fin s) :
    (forgetColumn c).eval b j = DG285.Grid.eval c b j := by
  rw [RawCircuit.eval, DG285.Grid.eval]
  change compute (c.node j) b _ = compute (c.node j) b _
  apply congrArg (compute (c.node j) b)
  funext p
  exact forgetColumn_eval c b (predecessor j p)
termination_by j.val
decreasing_by exact p.isLt

theorem forgetColumn_accepted (c : DG285.Grid.Circuit n s) (b : Fin n → Bool) :
    (forgetColumn c).accepted b ↔ DG285.Grid.accepted c b := by
  change (forgetColumn c).eval b c.output = true ↔ DG285.Grid.eval c b c.output = true
  rw [forgetColumn_eval]

/-- The linear-size NAND network has a unique valid assignment for each accepting input. -/
theorem compile_circuit {n s : ℕ} (c : DG285.Grid.Circuit n s) : Compiled c := by
  let d := forgetColumn c
  let e := (Native.evaluationEquiv d).trans (Equiv.subtypeEquivRight (forgetColumn_accepted c))
  refine ⟨Native.Wire n s, Native.Gate s, inferInstance, inferInstance, Native.compile d,
    Native.compile_size d, e, ?_⟩
  intro x i
  rfl

#print axioms forgetColumn_eval
#print axioms forgetColumn_accepted
#print axioms compile_circuit
#print axioms Native.compile_size
#print axioms Native.compile
#print axioms Native.assignment
#print axioms Native.evaluationEquiv

end Andreev.Network
