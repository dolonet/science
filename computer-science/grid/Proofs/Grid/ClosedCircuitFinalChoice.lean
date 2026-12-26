import Grid.ClosedCircuitFinalFields
import Grid.ClosedCircuitGateAddress
import Grid.ClosedGraphTests

/-! The acceptance scan reads the static table of accepting symbols.
Only its selected, indexed last-layer body address is written. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit Complexity.CookTableau
open Graph (Slot Assign)

variable {q a r : ℕ} (M : Complexity.CookTableau.Machine q a r)

def accepted (j : Fin (alphabetSize q a)) : Bool :=
  ((cellIndex q a).symm j).2 == some M.accept

def finalChoice (j : Fin (alphabetSize q a)) : Graph.Program :=
  if accepted M j then
    Graph.testConst 40 27 j.val ≫ₛ ifPred 40 (lastSlotWord 35 ≫ₛ bodyAddress 19 2 26 27 35) .skip
  else .skip

def finalChoiceScan (js : List (Fin (alphabetSize q a))) : Graph.Program :=
  commands (js.map (finalChoice M))

def finalNumber (v : Values 96) : ℕ :=
  v 2*v 7+v 26*v 6+v 27*v 5+(v 5-1)+2

def finalChoiceTouched : List Slot := [19,35,46]++scratch++Graph.testRegisters

private theorem last_slot_eval (x : List Bool) (w : ℕ) (v : Values 96) (hv : Fits v w) :
    let u := Function.update v 35 (v 5-1)
    Fits u w ∧ Changes (lastSlotWord 35) (.start x) w v [] u := by
  let t := Function.update v 35 (v 5)
  have ht := updates_fit hv 35 _ (hv 5)
  have H := dec_changes (.start x) w t ht 35
  rw [show t 35 = v 5 by simp [t],
    show Function.update t 35 (v 5-1) = Function.update v 35 (v 5-1) from Function.update_idem ..] at H
  exact ⟨updates_fit hv 35 _ ((Nat.sub_le ..).trans_lt (hv 5)),
    (Graph.cp_changes (.start x) w v 35 5).seq H⟩

private theorem selected_final_eval (x : List Bool) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hf : v 92 < 2) (hb : finalNumber v < 2^w) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z 19 = finalNumber v ∧
      (∀ j ∉ [19,35,46]++scratch, z j = v j) ∧
      Changes (lastSlotWord 35 ≫ₛ bodyAddress 19 2 26 27 35) (.start x) w v [] z := by
  let u := Function.update v 35 (v 5-1)
  obtain ⟨hu,huE⟩ := last_slot_eval x w v hv
  have he : addrNum u 2 26 27 35 = finalNumber v := by simp [u,addrNum,finalNumber]
  have huF : u 92 < 2 := by simpa [u] using hf
  obtain ⟨z,hz,hzF,hzV,hzK,hzE⟩ := address_eval x w hw u hu huF 19 2 26 27 35
    (by unfold SafeAddress; decide) (he.symm ▸ hb)
  refine ⟨z,hz,hzF,hzV.trans he,?_,huE.seq hzE⟩
  intro j hj
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  exact (hzK j (by simpa using hj.2) hj.1.1 hj.1.2.2).trans (by simp [u,hj.1.2.1])

theorem final_choice_eval (x : List Bool) (w : ℕ) (hw : 0 < w)
    (v : Values 96) (hv : Fits v w) (hf40 : v 40 < 2) (hf92 : v 92 < 2)
    (hS : alphabetSize q a < 2^w) (hV : finalNumber v < 2^w) (j : Fin (alphabetSize q a)) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 19 = (if accepted M j && decide (v 27 = j.val) then finalNumber v else v 19) ∧
      (∀ i ∉ finalChoiceTouched, z i = v i) ∧ Changes (finalChoice M j) (.start x) w v [] z := by
  cases hA : accepted M j with
  | false => exact ⟨v,hv,hf40,hf92,by simp [hA],fun _ _ => rfl,by rw [finalChoice,hA]; exact .skip _⟩
  | true =>
    obtain ⟨t,⟨ht,htF,htK⟩,htE⟩ := Graph.test_const_changes (.start x) w v hv hw hf40 27 (by decide)
      j.val (j.isLt.trans hS)
    have ht40 : t 40 < 2 := htF.symm ▸ flag_lt_two _
    have ht92 : t 92 < 2 := (htK 92 (by decide)).symm ▸ hf92
    by_cases hj : v 27 = j.val
    · have hT : finalNumber t = finalNumber v := by
        simp only [finalNumber,htK 2 (by decide),htK 7 (by decide),htK 26 (by decide),htK 6 (by decide),
          htK 27 (by decide),htK 5 (by decide)]
      obtain ⟨z,hz,hzF,hzV,hzK,hzE⟩ := selected_final_eval x w hw t ht ht92 (hT.symm ▸ hV)
      have th : (40 : Slot) ∉ [19,35,46]++scratch := by decide
      refine ⟨z,hz,(hzK 40 th).symm ▸ ht40,hzF,by simpa [hA,hj,hT] using hzV,?_,?_⟩
      · intro i hi
        rw [finalChoiceTouched,List.mem_append,not_or] at hi
        exact (hzK i hi.1).trans (htK i hi.2)
      · rw [finalChoice,hA]
        exact htE.seq (branch_flag (.start x) w t hw 40 (decide (v 27 = j.val)) htF
          (lastSlotWord 35 ≫ₛ bodyAddress 19 2 26 27 35) .skip (by simpa [hj] using hzE))
    · refine ⟨t,ht,ht40,ht92,by simpa [hA,hj] using htK 19 (by decide),
        fun i hi => htK i (fun e => hi (List.mem_append.mpr (Or.inr e))),?_⟩
      rw [finalChoice,hA]
      exact htE.seq (branch_flag (.start x) w t hw 40 (decide (v 27 = j.val)) htF
        (lastSlotWord 35 ≫ₛ bodyAddress 19 2 26 27 35) .skip (by simp [hj]; exact .skip _))

theorem final_choice_scan_eval (x : List Bool) (w : ℕ) (hw : 0 < w)
    (hS : alphabetSize q a < 2^w) (j : Fin (alphabetSize q a)) (js : List (Fin (alphabetSize q a)))
    (v : Values 96) (hv : Fits v w) (hf40 : v 40 < 2) (hf92 : v 92 < 2)
    (hj : v 27 = j.val) (hV : finalNumber v < 2^w) :
    ∃ z, Fits z w ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 19 = (if accepted M j && decide (j ∈ js) then finalNumber v else v 19) ∧
      (∀ i ∉ finalChoiceTouched, z i = v i) ∧ Changes (finalChoiceScan M js) (.start x) w v [] z := by
  induction js generalizing v with
  | nil => exact ⟨v,hv,hf40,hf92,by simp,fun _ _ => rfl,.skip _⟩
  | cons i js ih =>
    obtain ⟨t,ht,ht40,ht92,htV,htK,htE⟩ := final_choice_eval M x w hw v hv hf40 hf92 hS hV i
    have hT : finalNumber t = finalNumber v := by
      simp only [finalNumber,htK 2 (by decide),htK 7 (by decide),htK 26 (by decide),htK 6 (by decide),
        htK 27 (by decide),htK 5 (by decide)]
    obtain ⟨z,hz,hz40,hz92,hzV,hzK,hzE⟩ := ih t ht ht40 ht92 ((htK 27 (by decide)).trans hj) (hT.symm ▸ hV)
    have hi : v 27 = i.val ↔ j = i := by rw [hj,Fin.ext_iff]
    refine ⟨z,hz,hz40,hz92,?_,fun a ha => (hzK _ ha).trans (htK _ ha),htE.seq hzE⟩
    by_cases h : j = i
    · subst i
      cases ha : accepted M j <;> simp [ha,hT,htV,hj] at hzV ⊢ <;> exact hzV
    · simp [htV,h,hT,hi] at hzV ⊢
      exact hzV

end Grid.Closed.Circuit
