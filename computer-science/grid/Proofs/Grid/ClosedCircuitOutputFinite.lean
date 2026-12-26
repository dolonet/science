import Grid.ClosedCircuitOutput
import Grid.RecognizeHard

/-! The finite-control output and prefix space bound can be discharged
by the single-gate implementation, without a runtime budget oracle. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit

theorem finite_from_gate_cases {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool)
    (h : WireGateCases P bits polarity) :
    ∃ t : State 96, (wireCode P polarity).finiteMachine.Path ⟨0,Store.start 96 bits⟩ (wireOutput P bits polarity) t ∧
      (wireCode P polarity).finiteMachine.stepState t = none ∧
      ∀ (seen : List Bool) (u : State 96),
        (wireCode P polarity).finiteMachine.Path ⟨0,Store.start 96 bits⟩ seen u →
          Closed.Machine.cells u.store ≤ 96*(physicalWidth P bits.length+1) := by
  obtain ⟨z,_,he⟩ := wire_eval_from_gate_cases P bits polarity h
  let c := wireCode P polarity
  let t : State 96 := ⟨c.length,bank (.start bits) (physicalWidth P bits.length) z⟩
  have ht : c.compile.get? t.pc = none := List.get?_eq_none.mpr (by simp [t,Code.compile])
  have hall (j : Fin 96) : (t.store.work j).size ≤ physicalWidth P bits.length := by
    simp [t,bank]
  refine ⟨t,(Code.finite_path c).mpr he.compiled,?_,?_⟩
  · rw [Code.finite_stepState]
    simp [Closed.Machine.step,ht]
  · intro _ _ hu
    exact Closed.Machine.uniform_prefix he.compiled ht ((Code.finite_path c).mp hu) hall

theorem output_polynomial {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) :
    ∃ K d : ℕ, ∀ bits : List Bool, ∀ polarity,
      (wireOutput P bits polarity).length ≤ K*(bits.length+1)^d := by
  obtain ⟨K,d,h⟩ := Languages.circuit_size P
  exact ⟨K,d,fun bits polarity => h bits polarity _ (wireOutput_spec P bits polarity)⟩

theorem output_row {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (k : ℕ) :
    Physical.Direct.Row (wireOutput P bits true) (k+2) 1 3 (L bits) ∧
      Physical.Direct.Row (wireOutput P bits false) 1 (k+2) 3 (L bits) := by
  obtain ⟨⟨a,ha,haR⟩,⟨b,hb,hbR⟩⟩ := Physical.Direct.circuit P bits k
  rw [← RegLocal.circuitBook_value,wireOutput_spec P bits true] at ha
  rw [← RegLocal.circuitBook_value,wireOutput_spec P bits false] at hb
  exact ⟨(Option.some.inj ha).symm ▸ haR,(Option.some.inj hb).symm ▸ hbR⟩

end Grid.Closed.Circuit
