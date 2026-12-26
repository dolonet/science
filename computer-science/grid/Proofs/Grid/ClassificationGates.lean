import Grid.ClassificationCircuit
import Grid.ClosedCircuitOutputFinite

/-! All nonlocal requirements on the circuit reduction follow from
the two physical modes of the gate dispatcher. -/
namespace Grid.Classification
open Languages Closed.Circuit
open TimeCircuit (PolynomialDecider)

theorem tape_writer {L : Language} {q a r : ℕ}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (b : Bool)
    (hg : ∀ bits, WireGateCases P bits b) : Prints P b := by
  refine ⟨_,_,(wireCode P b).finiteMachine,96*(scale P+1),fun x => ?_⟩
  obtain ⟨t,hp,ht,hu⟩ := finite_from_gate_cases P x b (hg x)
  exact ⟨wireOutput P x b,t,wireOutput_spec P x b,hp,ht,
    fun seen u h => (hu seen u h).trans (logarithmic _ _)⟩

theorem classification_of_gates
    (hg : ∀ {L : Language} {q a r : ℕ} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
      (bits : Bits) (b : Bool), WireGateCases P bits b) : Statement :=
  assemble (circuit_of_prints (fun P b => tape_writer P b (fun x => hg P x b)))

end Grid.Classification
