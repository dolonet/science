import Grid.ClosedCircuitGateDecode
import Grid.ClosedSeqRight

/-! Decode the running acceptance disjunction's offset and the two
components of its current tableau cell. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit
open Graph (Slot Assign)

def outputOffset : Graph.Program := Graph.cp 44 17 ≫ₛ Graph.sub 44 9

def outputOffsetWords : List GateWord := [.arithmetic (.copy 44 17),.arithmetic (.minus 44 9)]

def finalDecodeWords : List GateWord :=
  [.arithmetic (.down 44),.division 26 27 44 4,.arithmetic (.copy 18 17),
    .arithmetic (.down 18),.arithmetic (.zero 19)]

def finalDecode : Graph.Program :=
  Graph.dec 44 ≫ₛ Graph.div 26 27 44 4 ≫ₛ Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ erase 19

theorem outputOffset_eval (x : List Bool) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hf : v 92 < 2) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z 44 = v 17-v 9 ∧
      (∀ j ∉ [44]++scratch, z j = v j) ∧ Changes outputOffset (.start x) w v [] z := by
  have H : GateWord.fits w outputOffsetWords v := by
    have H₁ := hv 17
    have H₂ := (Nat.sub_le (v 17) (v 9)).trans_lt H₁
    simpa [outputOffsetWords,GateWord.fits,GateWord.addresses,GateWord.distinct,
      GateWord.legal,GateWord.bound,GateWord.model,Assign.model,Assign.addresses,
      Assign.target,Assign.value,Function.update] using And.intro H₁ H₂
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw outputOffsetWords v v hv hf
    (fun _ _ => rfl) H
  refine ⟨z,hz,hzF,?_,?_,hzE⟩
  · rw [hzM 44 (by decide)]
    simp [outputOffsetWords,GateWord.models,GateWord.model,Assign.model,Assign.target,
      Assign.value,Function.update]
  · intro j hj
    rw [List.mem_append,not_or] at hj
    exact (hzM j hj.2).trans (GateWord.models_keep _ _ _
      ((by decide : ∀ i : Slot, i ∉ [44] → i ∉ outputOffsetWords.bind GateWord.targets) j hj.1))

theorem finalDecode_eval (x : List Bool) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hf : v 92 < 2) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z 26 = (v 44-1)/v 4 ∧ z 27 = (v 44-1)%v 4 ∧
      z 18 = v 17-1 ∧ z 19 = 0 ∧ (∀ j ∉ [44,26,27,18,19]++scratch, z j = v j) ∧
      Changes finalDecode (.start x) w v [] z := by
  have H : GateWord.fits w finalDecodeWords v := by
    have H₁ := (Nat.sub_le (v 44) 1).trans_lt (hv 44)
    have H₂ := hv 17
    have H₃ := (Nat.sub_le (v 17) 1).trans_lt H₂
    simpa [finalDecodeWords,GateWord.fits,GateWord.addresses,GateWord.distinct,
      GateWord.legal,GateWord.bound,GateWord.model,Assign.model,Assign.addresses,
      Assign.target,Assign.value,Function.update,Nat.two_pow_pos] using ⟨H₁,H₂,H₃⟩
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw finalDecodeWords v v hv hf
    (fun _ _ => rfl) H
  refine ⟨z,hz,hzF,?_,?_,?_,?_,?_,hzE⟩
  all_goals first
    | (rw [hzM _ (by decide)]
       simp [finalDecodeWords,GateWord.models,GateWord.model,Assign.model,Assign.target,
         Assign.value,Function.update])
    | (intro j hj
       rw [List.mem_append,not_or] at hj
       exact (hzM j hj.2).trans (GateWord.models_keep _ _ _
         ((by decide : ∀ i : Slot, i ∉ [44,26,27,18,19] → i ∉ finalDecodeWords.bind GateWord.targets) j hj.1)))

end Grid.Closed.Circuit
