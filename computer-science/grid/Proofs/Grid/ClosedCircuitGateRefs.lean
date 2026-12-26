import Grid.ClosedCircuitGateAddress
import Grid.ClosedGraphTests
import Grid.ClosedSeqView

/-! Read back the referenced cells at earlier times, including the
constant blank references used beyond either end of the band. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot Assign)

def Except (v z : Values 96) (touched : List Slot) : Prop := ∀ j ∉ touched, z j = v j

theorem Except.then {v u z : Values 96} {a b : List Slot}
    (hu : Except v u a) (hz : Except u z b) : Except v z (a++b) := by
  intro j hj
  rw [List.mem_append,not_or] at hj
  exact (hz j hj.2).trans (hu j hj.1)

theorem Except.widen {v u : Values 96} {a b : List Slot}
    (h : Except v u a) (hab : a ⊆ b) : Except v u b :=
  fun j hj => h j (fun ha => hj (hab ha))

def prior (v : Values 96) (p a : Slot) :=
  (v 25-1)*v 7+v p*v 6+v a*v 5+(v 5-1)+2

def previousPrep : List GateWord :=
  [.arithmetic (.copy 34 25),.arithmetic (.down 34),.arithmetic (.copy 35 5),.arithmetic (.down 35)]

def previousTouched (d : Slot) : List Slot := [d,34,35,46]++scratch

theorem previous_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) (d p a : Slot)
    (hd : d = 18 ∨ d = 19) (hp : p = 26 ∨ p = 36) (ha : a = 27 ∨ a = 31 ∨ a = 32 ∨ a = 33)
    (hV : prior v p a < 2^w) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z d = prior v p a ∧
      Except v z (previousTouched d) ∧ Changes (previousRef d p a) (.start x) w v [] z := by
  have h : GateWord.fits w previousPrep v := by
    have hb := hv 25
    have hc := hv 5
    simp [previousPrep,GateWord.fits,GateWord.legal,GateWord.distinct,GateWord.addresses,
      GateWord.bound,GateWord.model,Assign.model,Assign.target,Assign.value,Assign.addresses,Function.update]
    exact ⟨hb,(Nat.sub_le ..).trans_lt hb,hc,(Nat.sub_le ..).trans_lt hc⟩
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw previousPrep v v hv hf (fun _ _ => rfl) h
  have hK : Except v z ([34,35]++scratch) := by
    intro j hj
    rw [List.mem_append,not_or] at hj
    exact (hzM j hj.2).trans (GateWord.models_keep _ _ _
      ((by decide : ∀ a : Slot, a ∉ [34,35] → a ∉ previousPrep.bind GateWord.targets) j hj.1))
  have h34 : z 34 = v 25-1 := by
    rw [hzM 34 (by decide)]
    simp [previousPrep,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update]
  have h35 : z 35 = v 5-1 := by
    rw [hzM 35 (by decide)]
    simp [previousPrep,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,Function.update]
  have hs : SafeAddress d 34 p a 35 := by
    rcases hd with rfl|rfl <;> rcases hp with rfl|rfl <;> rcases ha with rfl|rfl|rfl|rfl <;> unfold SafeAddress <;> decide
  have hep : z p = v p := hK _ (by rcases hp with rfl|rfl <;> decide)
  have hea : z a = v a := hK _ (by rcases ha with rfl|rfl|rfl|rfl <;> decide)
  have hEq : addrNum z 34 p a 35 = prior v p a := by
    simp only [addrNum,prior,h34,h35,hep,hea,hK 5 (by decide),hK 6 (by decide),hK 7 (by decide)]
  obtain ⟨u,hu,huF,huV,huK,huE⟩ := address_eval x w hw z hz hzF d 34 p a 35 hs (hEq.symm ▸ hV)
  refine ⟨u,hu,huF,huV.trans hEq,fun j hj => ?_,?_⟩
  · simp only [previousTouched,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    exact (huK j (by simpa using hj.2) hj.1.1 hj.1.2.2.2).trans
      (hK j (by simp [hj.1.2.1,hj.1.2.2.1]; simpa using hj.2))
  · change Changes (Graph.cp 34 25 ≫ₛ Graph.dec 34 ≫ₛ lastSlotWord 35) (.start x) w v [] z at hzE
    obtain ⟨q,h₁,H⟩ := hzE.seq_empty
    obtain ⟨s,h₂,h₃⟩ := H.seq_empty
    exact h₁.seq (h₂.seq (h₃.seq huE))

def compareTouched : List Slot := [40,93,94]

def cmpSafe (j : Slot) := Graph.graphTest.Other j

theorem test_equal (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 40 < 2) {a b : Slot} (ha : cmpSafe a) (hb : cmpSafe b) :
    ∃ z, Fits z w ∧ z 40 = (decide (v a = v b)).toNat ∧ Except v z compareTouched ∧
      Changes (Graph.testEq 40 a b) (.start x) w v [] z := by
  obtain ⟨z,⟨hz,hzV,hzK⟩,hzE⟩ := Graph.graphTest.checkEQ_changes (.start x) w v hv hw hf ha hb
  have H : ∀ j : Slot, j ∉ compareTouched → Graph.graphTest.Other j := by decide
  exact ⟨z,hz,hzV,fun j hj => hzK j (H j hj),hzE⟩

theorem test_less (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 40 < 2) {a b : Slot} (ha : cmpSafe a) (hb : cmpSafe b) :
    ∃ z, Fits z w ∧ z 40 = (decide (v a < v b)).toNat ∧ Except v z compareTouched ∧
      Changes (Macro.lt 40 a b 93 94) (.start x) w v [] z := by
  obtain ⟨z,⟨hz,hzV,hzK⟩,hzE⟩ := Graph.graphTest.checkLT_changes (.start x) w v hv hw hf ha hb
  have H : ∀ j : Slot, j ∉ compareTouched → Graph.graphTest.Other j := by decide
  exact ⟨z,hz,hzV,fun j hj => hzK j (H j hj),hzE⟩

def absentTouched (d : Slot) : List Slot := d::Graph.testRegisters

theorem absent_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 40 < 2) (d a : Slot) (hd : d ≠ 40)
    (ha : a ∉ Graph.testRegisters) (blank : ℕ) (hb : blank < 2^w) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z d = (decide (v a = blank)).toNat ∧ Except v z (absentTouched d) ∧
      Changes (absentRef d a blank) (.start x) w v [] z := by
  obtain ⟨z,⟨hz,hzV,hzK⟩,hzE⟩ := Graph.test_const_changes (.start x) w v hv hw hf a ha blank hb
  let b := decide (v a = blank)
  let u := Function.update z d b.toNat
  have hu : Fits u w := updates_fit hz _ _ ((flag_lt_two b).trans_le (below_pow w hw))
  refine ⟨u,hu,?_,Function.update_same ..,?_,hzE.seq ?_⟩
  · simpa [u,Ne.symm hd,hzV,b] using flag_lt_two b
  · intro j hj
    simp only [absentTouched,List.mem_cons,not_or] at hj
    simpa [u,hj.1] using hzK j hj.2
  · apply branch_flag (.start x) w z hw 40 b hzV (install d 1) (erase d)
    by_cases h : v a = blank
    · simpa [u,b,h] using install_changes (.start x) w z d 1 (below_pow w hw)
    · simpa [u,b,h] using erase_changes (.start x) w z d

end Grid.Closed.Circuit
