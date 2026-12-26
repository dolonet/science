import Grid.ClosedCircuitGateBody
import Grid.ClosedCircuitDispatch

/-! Connect the closed body evaluator and the final-disjunction
evaluator to both physical passes of the signed circuit writer. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau

theorem body_gate_execution {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) (polarity : Bool) :
    BodyGateExecution P x polarity := by
  intro emit k v t p a s i g hv hR hi h40 h92 hB hCount
  have hm : v 10 = sourceGateCount P x := by
    simpa only [sourceGateCount,List.length_map] using hR.gates
  exact body_gate_eval P x emit polarity k v t p a s hR ⟨hv,hm,hi,hR.zero,h40,h92,hB,hCount⟩

theorem wire_gate_cases {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) (polarity : Bool) :
    WireGateCases P x polarity :=
  wire_gate_cases_from_body P x polarity (body_gate_execution P x polarity)

theorem wire_finite {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) :
    ∃ t : State 96, (wireCode P polarity).finiteMachine.Path ⟨0,Store.start 96 bits⟩ (wireOutput P bits polarity) t ∧
      (wireCode P polarity).finiteMachine.stepState t = none ∧
      ∀ (seen : List Bool) (u : State 96),
        (wireCode P polarity).finiteMachine.Path ⟨0,Store.start 96 bits⟩ seen u →
          Closed.Machine.cells u.store ≤ 96*(physicalWidth P bits.length+1) :=
  finite_from_gate_cases P bits polarity (wire_gate_cases P bits polarity)

end Grid.Closed.Circuit
