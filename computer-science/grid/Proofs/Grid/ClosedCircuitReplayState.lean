import Grid.ClosedGraphReduction
import Grid.TimeCircuitStream

/-! Common data retained across the circuit replays. The arithmetic
layout is fixed before a scan; the witness of its correctness is not
part of the register-machine program. -/
namespace Grid.Closed.Circuit
open Register Complexity.Stream TimeCircuit
open Graph (Slot Program deliverySaved edgeEvent sendRows sendCount rowCount ReplayLoop)

def fixedSlots : List Slot := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,24]

def Fixed (v u : Values 96) : Prop := ∀ j ∈ fixedSlots, u j = v j

structure ReplayLayout (I : Values 96 → Prop) (m out : ℕ) : Prop where
  fixed : ∀ v u, I v → Fixed v u → I u
  cells : ∀ v, I v → v 11 = m+3
  guards : ∀ v, I v → v 12 = m+2
  gates : ∀ v, I v → v 10 = m
  output : ∀ v, I v → v 13 = out
  zero : ∀ v, I v → v 14 = 0

def Mark (emit : Bool) (k : ℕ) (v : Values 96) : Prop :=
  emit = true → v 56 = 2^k-1

def Live (I : Values 96 → Prop) (emit : Bool) (k : ℕ) (v : Values 96) : Prop :=
  I v ∧ Mark emit k v ∧ v 40 < 2 ∧ v 92 < 2

def BeforeGates (I : Values 96 → Prop) (emit : Bool) (k : ℕ) (v : Values 96) : Prop :=
  Live I emit k v ∧ v 20 < 2

def Ready (I : Values 96 → Prop) (emit : Bool) (k : ℕ) (v : Values 96) : Prop :=
  BeforeGates I emit k v ∧ v 23 < 2

def GateReady (I : Values 96 → Prop) (emit : Bool) (k : ℕ) (v : Values 96) : Prop :=
  Live I emit k v ∧ v 23 < 2

theorem Live.kept {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    {emit : Bool} {k : ℕ} {v u : Values 96} (h : Live I emit k v) (hv : Fixed v u)
    (h56 : u 56 = v 56) (h40 : u 40 = v 40) (h92 : u 92 = v 92) : Live I emit k u :=
  ⟨spec.fixed v u h.1 hv,fun e => h56.trans (h.2.1 e),h40.symm ▸ h.2.2.1,h92.symm ▸ h.2.2.2⟩

def issueGate (C : Complexity.Guard.Circuit m) (polarity : Bool) (i : ℕ) : List Record :=
  if hi : i < m then [gateRecord polarity ⟨i,hi⟩ (C.gate ⟨i,hi⟩)] else []

def finishEvent (m out : ℕ) (polarity : Bool) : List Record :=
  [(.finish (!polarity),load m 0 0 out 0 0)]

def circuitEvents (C : Complexity.Guard.Circuit m) (polarity : Bool) : List Record :=
  Graph.startEvent m ++ Graph.guardRows m ++ finishEvent m C.out.val polarity ++
    Graph.replayPrefix (issueGate C polarity) m

private theorem bind_single {α β : Type} (l : List α) (f : α → β) :
    l.bind (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.cons_bind,List.singleton_append,List.map_cons,ih]

theorem gate_events_eq (C : Complexity.Guard.Circuit m) (polarity : Bool) :
    Graph.replayPrefix (issueGate C polarity) m =
      (List.finRange m).map (fun i => gateRecord polarity i (C.gate i)) := by
  rw [Graph.replayPrefix,← Graph.finRange_values,List.map_bind]
  have h : (fun i : Fin m => issueGate C polarity i.val) = fun i => [gateRecord polarity i (C.gate i)] := by
    funext i
    rw [issueGate,dif_pos i.isLt]
  rw [h,bind_single]

theorem events_eq (C : Complexity.Guard.Circuit m) (polarity : Bool) :
    circuitEvents C polarity = recordsCircuit polarity C := by
  rw [circuitEvents,recordsCircuit,gate_events_eq,Graph.guardRows,Graph.replayPrefix]
  unfold Graph.guardEvent
  rw [bind_single,preamble,List.range_eq_range',Nat.add_zero]
  simp [Graph.startEvent,finishEvent,List.append_assoc]

theorem finish_refs (m out : ℕ) (h : out < m) (p : Bool) :
    ∀ b ∈ code (.finish (!p)), ∀ e ∈ b.pos ++ b.neg, e.eval (load m 0 0 out 0 0) < m+3 := by
  cases p <;> intro b hb e he
  all_goals
    simp only [Bool.not_false,Bool.not_true,code,List.mem_cons,List.not_mem_nil,or_false] at hb
    subst b
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
  all_goals simp only [inside,stop,Expr.eval,load]; omega

end Grid.Closed.Circuit
