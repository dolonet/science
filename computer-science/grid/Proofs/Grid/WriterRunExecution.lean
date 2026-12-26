import Grid.WriterRunTargets
import Grid.WriterRunMachine

/-! Concrete serialized register payloads at every reached state of
both writer runs, together with the previously identified output. The
continuation control and primitive lowering are model interfaces. -/
namespace Grid.WriterRun
open Grid.CircuitRun Grid.Complexity.Stream

def Frame.payload {w : ℕ} (a : Frame w) : List Bool := serializeWords a.saved ++ a.flags

@[simp] theorem Frame.payload_length {w : ℕ} (a : Frame w) : a.payload.length = a.bits := by
  simp [Frame.payload,Frame.bits,serializeWords_length]

namespace Program.Stack

def payload {w : ℕ} {R : Type} : {α : Type} → Stack w R α → List Bool
  | _, .halt => []
  | _, .following _ k => payload k
  | _, .release f k => f.payload ++ payload k

@[simp] theorem payload_length {w : ℕ} {R α : Type} (k : Stack w R α) : k.payload.length = k.bits := by
  induction k with
  | halt => rfl
  | following _ _ ih => exact ih
  | release f k ih => simp only [payload,bits,List.length_append,Frame.payload_length,ih]

end Program.Stack

namespace Graph
open Program

theorem execution {states alphabet : ℕ} (M : LogGraph.Machine states alphabet) :
    ∃ C : ℕ, ∀ (x : List Bool) (σ : Type) (put : Put σ) (s : σ),
      let code := execute M x put s
      let answer := RowBridge.writeBook (RegLocal.graphSource M x) put s
      Reached code ⟨Option σ,.done answer,.halt⟩ ∧
      ∀ u : State 0 (Option σ), Reached code u → u.stack.payload.length ≤ C*(x.length+2).size := by
  obtain ⟨C,h⟩ := graph_logarithmic M
  refine ⟨C,fun x σ put s => ⟨?_,?_⟩⟩
  · rw [← execute_value]
    exact completes _
  · intro u hu
    rw [Stack.payload_length]
    exact reached_bits (h x σ put s) hu

end Graph

namespace Circuit
open Program Grid.TimeCircuit

theorem execution {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) :
    ∃ C : ℕ, ∀ (x : List Bool) (p : Bool) (σ : Type) (put : Put σ) (s : σ),
      let code := execute P x p put s
      let answer := RowBridge.writeBook (RegLocal.circuitSource P x p) put s
      Reached code ⟨Option σ,.done answer,.halt⟩ ∧
      ∀ u : State 0 (Option σ), Reached code u → u.stack.payload.length ≤ C*(x.length+2).size := by
  obtain ⟨C,h⟩ := circuit_logarithmic P
  refine ⟨C,fun x p σ put s => ⟨?_,?_⟩⟩
  · rw [← execute_value]
    exact completes _
  · intro u hu
    rw [Stack.payload_length]
    exact reached_bits (h x p σ put s) hu

end Circuit
end Grid.WriterRun
