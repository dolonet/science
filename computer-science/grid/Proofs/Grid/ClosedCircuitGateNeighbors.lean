import Grid.ClosedCircuitGateRefs
import Grid.ClosedSeqRight

/-! Read either neighbor of a tableau cell or select the constant blank
reference when the requested neighbor is outside the finite band. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot)

def priorAt (v : Values 96) (p : ℕ) (a : Slot) :=
  (v 25-1)*v 7+p*v 6+v a*v 5+(v 5-1)+2

def neighborsTouched (d : Slot) : List Slot := [d,34,35,36,46]++scratch++Graph.testRegisters

private theorem prepare_left (x : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w) :
    let t := Function.update v 36 (v 26-1)
    Fits t w ∧ Changes (Graph.cp 36 26 ≫ₛ Graph.dec 36) (.start x) w v [] t := by
  let u := Function.update v 36 (v 26)
  have hu := updates_fit hv 36 _ (hv 26)
  have ht := updates_fit hv 36 (v 26-1) ((Nat.sub_le ..).trans_lt (hv 26))
  have hd := dec_changes (.start x) w u hu 36
  rw [show u 36 = v 26 by simp [u],show Function.update u 36 (v 26-1) =
    Function.update v 36 (v 26-1) from Function.update_idem ..] at hd
  exact ⟨ht,(Graph.cp_changes (.start x) w v 36 26).seq hd⟩

private theorem prepare_right (x : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w)
    (h : v 26+1 < 2^w) :
    let t := Function.update v 36 (v 26+1)
    Fits t w ∧ Changes (Graph.cp 36 26 ≫ₛ Graph.inc 36) (.start x) w v [] t := by
  let u := Function.update v 36 (v 26)
  have hu := updates_fit hv 36 _ (hv 26)
  have H : u 36 = v 26 := by simp [u]
  have hd := inc_changes (.start x) w u hu 36 (H.symm ▸ h)
  rw [H,show Function.update u 36 (v 26+1) = Function.update v 36 (v 26+1) from Function.update_idem ..] at hd
  exact ⟨updates_fit hv 36 _ h,(Graph.cp_changes (.start x) w v 36 26).seq hd⟩

private theorem neighbors_left_keep (d : Slot) {v u : Values 96} (h : Except v u (absentTouched d)) :
    Except v u (neighborsTouched d) := by
  apply h.widen
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · simp [neighborsTouched]
  · exact List.mem_append.mpr (Or.inr hj)

private theorem neighbors_right_keep (d : Slot) {v u : Values 96} (h : Except v u (previousTouched d)) :
    Except v u (neighborsTouched d) := by
  apply h.widen
  intro j hj
  simp only [previousTouched,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hj
  simp only [neighborsTouched,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem left_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf40 : v 40 < 2) (hf92 : v 92 < 2)
    (blank : ℕ) (hB : blank < 2^w)
    (hA : v 26 ≠ 0 → priorAt v (v 26-1) 31 < 2^w) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 18 = (if v 26 = 0 then (decide (v 31 = blank)).toNat else priorAt v (v 26-1) 31) ∧
      Except v z (neighborsTouched 18) ∧ Changes (leftRef 18 31 blank) (.start x) w v [] z := by
  by_cases h : v 26 = 0
  · obtain ⟨z,hz,hzF,hzV,hzK,hzE⟩ := absent_eval x w hw v hv hf40 18 31 (by decide) (by decide) blank hB
    have H := ifZero_changes (.start x) w v hv 26 (absentRef 18 31 blank)
      (Graph.cp 36 26 ≫ₛ Graph.dec 36 ≫ₛ previousRef 18 36 31) (by rwa [if_pos h])
    exact ⟨z,hz,hzF,by rwa [hzK 92 (by decide)],by simpa [h] using hzV,neighbors_left_keep _ hzK,H⟩
  · let t := Function.update v 36 (v 26-1)
    obtain ⟨ht,htE⟩ := prepare_left x w v hv
    have ht40 : t 40 = v 40 := by simp [t]
    have ht92 : t 92 = v 92 := by simp [t]
    have hp : prior t 36 31 = priorAt v (v 26-1) 31 := by simp [prior,priorAt,t]
    obtain ⟨z,hz,hz92,hzV,hzK,hzE⟩ := previous_eval x w hw t ht (ht92.symm ▸ hf92) 18 36 31
      (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (hp.symm ▸ hA h)
    have h40 : z 40 = v 40 := (hzK _ (by decide)).trans ht40
    have hK : Except v z (neighborsTouched 18) := by
      intro j hj
      have h' : j ∉ previousTouched 18 := fun H => hj (by
        simp [neighborsTouched,previousTouched] at *; tauto)
      have h36 : j ≠ 36 := fun h => hj (h.symm ▸ (by decide : (36 : Slot) ∈ neighborsTouched 18))
      exact (hzK j h').trans (by simp [t,h36])
    have H := ifZero_changes (.start x) w v hv 26 (absentRef 18 31 blank)
      (Graph.cp 36 26 ≫ₛ Graph.dec 36 ≫ₛ previousRef 18 36 31)
      (by rw [if_neg h]; exact Code.Eval.seq_right htE hzE)
    exact ⟨z,hz,h40.symm ▸ hf40,hz92,by simpa [h,hp] using hzV,hK,H⟩

theorem right_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf40 : v 40 < 2) (hf92 : v 92 < 2) (hs : v 26 < v 3)
    (blank : ℕ) (hB : blank < 2^w)
    (hA : v 26+1 ≠ v 3 → priorAt v (v 26+1) 33 < 2^w) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 19 = (if v 26+1 = v 3 then (decide (v 33 = blank)).toNat else priorAt v (v 26+1) 33) ∧
      Except v z (neighborsTouched 19) ∧ Changes (rightRef 19 33 blank) (.start x) w v [] z := by
  let t := Function.update v 36 (v 26+1)
  obtain ⟨ht,htE⟩ := prepare_right x w v hv ((Nat.succ_le_of_lt hs).trans_lt (hv 3))
  have tKeep : Except v t [36] := by intro j h; simp [t,show j ≠ 36 by simpa using h]
  obtain ⟨u,hu,huV,huK,huE⟩ := test_equal x w hw t ht (by simpa [t] using hf40)
    (a:=36) (b:=3) (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
  have hU : Except v u ([36]++compareTouched) := tKeep.then huK
  have huFlag : u 40 = (decide (v 26+1 = v 3)).toNat := by simpa [t] using huV
  have hu40 : u 40 < 2 := huFlag.symm ▸ flag_lt_two _
  have hu92 : u 92 < 2 := (hU 92 (by decide)).symm ▸ hf92
  by_cases h : v 26+1 = v 3
  · obtain ⟨z,hz,hz40,hzV,hzK,hzE⟩ := absent_eval x w hw u hu hu40 19 33 (by decide) (by decide) blank hB
    have H := branch_flag (.start x) w u hw 40 (decide (v 26+1 = v 3)) huFlag (absentRef 19 33 blank)
      (previousRef 19 36 33) (by simpa [h] using hzE)
    have hKeep : Except v z (neighborsTouched 19) := (hU.then hzK).widen
      (by decide : ([36]++compareTouched)++absentTouched 19 ⊆ neighborsTouched 19)
    have hF : z 92 < 2 := (hzK 92 (by decide)).symm ▸ hu92
    exact ⟨z,hz,hz40,hF,by simpa [h,hU 33 (by decide)] using hzV,hKeep,
      Code.Eval.seq_right htE (huE.seq H)⟩
  · have h36 : u 36 = v 26+1 := by rw [huK 36 (by decide)]; simp [t]
    have hEq : prior u 36 33 = priorAt v (v 26+1) 33 := by
      simp only [prior,priorAt,h36,hU 25 (by decide),hU 7 (by decide),hU 6 (by decide),
        hU 33 (by decide),hU 5 (by decide)]
    obtain ⟨z,hz,hz92,hzV,hzK,hzE⟩ := previous_eval x w hw u hu hu92 19 36 33
      (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) (hEq.symm ▸ hA h)
    have H := branch_flag (.start x) w u hw 40 (decide (v 26+1 = v 3)) huFlag (absentRef 19 33 blank)
      (previousRef 19 36 33) (by simpa [h] using hzE)
    have hKeep : Except v z (neighborsTouched 19) := (hU.then hzK).widen
      (by decide : ([36]++compareTouched)++previousTouched 19 ⊆ neighborsTouched 19)
    have hF : z 40 < 2 := (hzK 40 (by decide)).symm ▸ hu40
    exact ⟨z,hz,hF,hz92,by simpa [h,hEq] using hzV,hKeep,Code.Eval.seq_right htE (huE.seq H)⟩

end Grid.Closed.Circuit
