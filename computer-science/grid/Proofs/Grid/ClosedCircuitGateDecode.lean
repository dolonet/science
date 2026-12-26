import Grid.ClosedCircuitGateWords

/-! Read back the mixed-radix fields of one tableau gate.
The word-level correctness holds at every gate index, including zero. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit CircuitRun Complexity.CookTableau
open Graph (Slot Assign)

namespace GateWord

def targets (c : GateWord) : List Slot := match c with
  | .arithmetic a => [a.target]
  | .division d e _ _ => [d,e]

theorem model_keep (c : GateWord) (v : Values 96) (j : Slot) (h : j ∉ c.targets) :
    c.model v j = v j := by
  cases c with
  | arithmetic a => simp [model,Assign.model,show j ≠ a.target by simpa [targets] using h]
  | division d e a b =>
    have he : j ≠ d ∧ j ≠ e := by simpa [targets] using h
    simp [model,he.1,he.2]

theorem models_keep (cs : List GateWord) (v : Values 96) (j : Slot)
    (h : j ∉ cs.bind targets) : models cs v j = v j := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_bind,List.mem_append,not_or] at h
    exact (ih (c.model v) h.2).trans (model_keep c v j h.1)

end GateWord

def bodyDecodeWords : List GateWord :=
  [.arithmetic (.copy 44 17),.arithmetic (.down 44),.arithmetic (.down 44),
    .division 25 45 44 7,.division 26 44 45 6,.division 27 28 44 5]

def tripleDecodeWords : List GateWord :=
  [.arithmetic (.copy 44 28),.arithmetic (.down 44),.division 29 30 44 24,
    .arithmetic (.times 44 4 4),.division 31 45 29 44,.division 32 33 45 4]

def bodyTouched : List Slot := [25,26,27,28,44,45]
def tripleTouched : List Slot := [29,30,31,32,33,44,45]

theorem bodyFields_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) :
    let i := v 17-2
    let j := i%v 7
    let k := j%v 6
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z 25 = i/v 7 ∧ z 26 = j/v 6 ∧
      z 27 = k/v 5 ∧ z 28 = k%v 5 ∧
      (∀ a, a ∉ scratch → a ∉ bodyTouched → z a = v a) ∧
      Changes bodyFields (.start x) w v [] z := by
  have h : GateWord.fits w bodyDecodeWords v := by
    have H := hv 17
    simp [bodyDecodeWords,GateWord.fits,GateWord.legal,GateWord.distinct,GateWord.addresses,
      GateWord.bound,GateWord.model,Assign.model,Assign.target,Assign.value,Assign.addresses,Function.update]
    omega
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw bodyDecodeWords v v hv hf (fun _ _ => rfl) h
  refine ⟨z,hz,hzF,?_,?_,?_,?_,fun a ha hb => ?_,hzE⟩
  · rw [hzM 25 (by decide)]
    simp [bodyDecodeWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
  · rw [hzM 26 (by decide)]
    simp [bodyDecodeWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
  · rw [hzM 27 (by decide)]
    simp [bodyDecodeWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
  · rw [hzM 28 (by decide)]
    simp [bodyDecodeWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
  · rw [hzM a ha]
    exact GateWord.models_keep _ _ _ ((by decide : ∀ a : Slot, a ∉ bodyTouched → a ∉ bodyDecodeWords.bind GateWord.targets) a hb)

theorem tripleFields_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) (hm : v 4*v 4 < 2^w) :
    let i := v 28-1
    let j := i/v 24
    let k := j%(v 4*v 4)
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z 29 = j ∧ z 30 = i%v 24 ∧
      z 31 = j/(v 4*v 4) ∧ z 32 = k/v 4 ∧ z 33 = k%v 4 ∧
      (∀ a, a ∉ scratch → a ∉ tripleTouched → z a = v a) ∧
      Changes tripleFields (.start x) w v [] z := by
  have h : GateWord.fits w tripleDecodeWords v := by
    have H := hv 28
    simp [tripleDecodeWords,GateWord.fits,GateWord.legal,GateWord.distinct,GateWord.addresses,
      GateWord.bound,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update,Nat.sub_sub]
    simp [Assign.addresses]
    exact ⟨H,(Nat.sub_le ..).trans_lt H,hm⟩
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw tripleDecodeWords v v hv hf (fun _ _ => rfl) h
  refine ⟨z,hz,hzF,?_,?_,?_,?_,?_,fun a ha hb => ?_,hzE⟩
  all_goals first
    | (rw [hzM _ (by decide)]; simp [tripleDecodeWords,GateWord.models,GateWord.model,Assign.model,
        Assign.target,Assign.value,Function.update])
    | (rw [hzM _ ha]; exact GateWord.models_keep _ _ _
        ((by decide : ∀ a : Slot, a ∉ tripleTouched → a ∉ tripleDecodeWords.bind GateWord.targets) a hb))

end Grid.Closed.Circuit
