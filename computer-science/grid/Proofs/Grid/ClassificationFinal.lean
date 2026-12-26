import Grid.ClassificationGates
import Grid.ClosedCircuitGateResult

/-! Theorem 16. The four sign cases and both width cases have a
single statement with the machine implementations discharged. -/
namespace Grid.Classification

theorem theorem16 : Statement :=
  classification_of_gates (fun P bits b => Closed.Circuit.wire_gate_cases P bits b)

end Grid.Classification
