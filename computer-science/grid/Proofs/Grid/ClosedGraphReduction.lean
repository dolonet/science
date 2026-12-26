import Grid.ClosedGraphOutput
import Grid.RecognizeHard

/-! A fixed finite-tape transducer for the NL lower bounds on rows.
Its exact wire output carries all five reduction equivalences. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

theorem graphWire_spec (M : LogGraph.Machine q a) (bits : List Bool) :
    RegLocal.graphBook M bits = some (graphWire M bits) := by
  rw [RegLocal.graphBook_value]
  exact RowBridge.graphBook_spec M bits

theorem wire_finite (M : LogGraph.Machine q a) (bits : List Bool) :
    ∃ t : State 96, (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ (graphWire M bits) t ∧
      (wireProgram M).finiteMachine.stepState t = none ∧
      ∀ (seen : List Bool) (u : State 96),
        (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ seen u →
          Closed.Machine.cells u.store ≤ 96*(initialWidth M bits.length+1) := by
  obtain ⟨z,_,he⟩ := wire_eval M bits
  let c := wireProgram M
  let t : State 96 := ⟨c.length,bank (.start bits) (initialWidth M bits.length) z⟩
  have ht : c.compile.get? t.pc = none := List.get?_eq_none.mpr (by simp [t,Code.compile])
  have h := he.compiled
  have hall (j : Fin 96) : (t.store.work j).size ≤ initialWidth M bits.length := by
    simp [t,bank]
  refine ⟨t,(Code.finite_path c).mpr h,?_,?_⟩
  · rw [Code.finite_stepState]
    simp [Closed.Machine.step,ht]
  · intro _ _ hu
    exact Closed.Machine.uniform_prefix h ht ((Code.finite_path c).mp hu) hall

theorem finite_reduction (M : LogGraph.Machine q a) :
    ∃ K d : ℕ, ∀ bits : List Bool,
      (graphWire M bits).length ≤ K*(bits.length+1)^d ∧
      Recognize.Reduction (RectReader.signsAtMost 1 1) (graphWire M bits) (Accepts M bits.get) ∧
      Recognize.Reduction (RectReader.widthAtMost 2) (graphWire M bits) (Accepts M bits.get) ∧
      ∃ t : State 96, (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ (graphWire M bits) t ∧
        (wireProgram M).finiteMachine.stepState t = none ∧
        ∀ seen u, (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ seen u →
          Closed.Machine.cells u.store ≤ 96*(initialWidth M bits.length+1) := by
  obtain ⟨K,d,hK⟩ := Languages.graph_size M
  refine ⟨K,d,fun bits => ⟨hK bits _ (graphWire_spec M bits),?_,?_,wire_finite M bits⟩⟩
  all_goals
    obtain ⟨out,hOut,h⟩ := Physical.Direct.graph M bits
    rw [← RegLocal.graphBook_value,graphWire_spec M bits] at hOut
    cases Option.some.inj hOut
  · exact Recognize.sign_row h
  · exact Recognize.pair_row h

theorem nl_finite_reduction {L : Languages.Language} (h : Languages.InNL L) :
    ∃ q a, ∃ M : LogGraph.Machine q a, ∃ K d : ℕ, ∀ bits : List Bool,
      (graphWire M bits).length ≤ K*(bits.length+1)^d ∧
      Recognize.Reduction (RectReader.signsAtMost 1 1) (graphWire M bits) (L bits) ∧
      Recognize.Reduction (RectReader.widthAtMost 2) (graphWire M bits) (L bits) ∧
      ∃ t : State 96, (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ (graphWire M bits) t ∧
        (wireProgram M).finiteMachine.stepState t = none ∧
        ∀ seen u, (wireProgram M).finiteMachine.Path ⟨0,Store.start 96 bits⟩ seen u →
          Closed.Machine.cells u.store ≤ 96*(initialWidth M bits.length+1) := by
  obtain ⟨q,a,M,hM⟩ := h
  obtain ⟨K,d,hK⟩ := finite_reduction M
  refine ⟨q,a,M,K,d,fun bits => ?_⟩
  exact (propext (hM bits)).symm ▸ hK bits

end Grid.Closed.Graph
