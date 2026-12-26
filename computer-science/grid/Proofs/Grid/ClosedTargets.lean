import Grid.ClosedCircuitSpace
import Grid.ClosedDigits

/-! Prefix bounds phrased directly for the finite local transition
machines. Registers are separate work tapes. A fixed alphabet symbol
marks the first cell and the unallocated boundary of each tape. -/
namespace Grid.Closed
open Code Machine

def FiniteMachine.stepState (m : FiniteMachine r n) (s : State r) : Option (List Bool × State r) :=
  if h : s.pc < n then m.step ⟨s.pc,h⟩ s.store else none

theorem Code.finite_stepState (p : Code r) (s : State r) :
    p.finiteMachine.stepState s = p.compile.step s := by
  by_cases h : s.pc < p.length+1
  · rw [FiniteMachine.stepState,dif_pos h,finite_step]
  · have hh : p.compile.get? s.pc = none := List.get?_eq_none.mpr (by simp [Code.compile]; omega)
    simp [FiniteMachine.stepState,h,Machine.step,hh]

inductive FiniteMachine.Path (m : FiniteMachine r n) : State r → List Bool → State r → Prop
  | nil (s) : Path m s [] s
  | cons {s t u a b} : m.stepState s = some (a,t) → Path m t b u → Path m s (a++b) u

theorem Code.finite_path (p : Code r) {s t : State r} {bits : List Bool} :
    p.finiteMachine.Path s bits t ↔ p.compile.Path s bits t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons h _ ih => exact .cons ((p.finite_stepState _).symm.trans h) ih
  · intro h
    induction h with
    | nil => exact .nil _
    | cons h _ ih => exact .cons ((p.finite_stepState _).trans h) ih

theorem Graph.finite_space (M : LogGraph.Machine q a) (input : List Bool) {out : List Bool} {u : State 96}
    (h : (program M).finiteMachine.Path ⟨0,Store.start 96 input⟩ out u) :
    Machine.cells u.store ≤ 96*(max 1 (scale M)*(input.length+2).size+1) :=
  space M input ((Code.finite_path _).mp h)

theorem Circuit.finite_space {q a r : ℕ} {L : List Bool → Prop}
    (P : TimeCircuit.PolynomialDecider (q:=q) (a:=a) (r:=r) L) (polarity : Bool) (input : List Bool)
    {out : List Bool} {u : State 96} (h : (program P polarity).finiteMachine.Path ⟨0,Store.start 96 input⟩ out u) :
    Machine.cells u.store ≤ 96*(max 1 (scale P)*(input.length+2).size+1) :=
  space P polarity input ((Code.finite_path _).mp h)

end Grid.Closed
