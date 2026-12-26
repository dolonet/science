import Grid.ClosedGraphReplay

/-! Derive the frame bound from the actual counted rows, print the
directory, and prepare the reference ruler for the second pass. -/
namespace Grid.Closed.Graph
open Register Code Macro CircuitTape ScanDigits

def headerParams : List Assign := [.copy 51 11,.plus 51 50,.up 51,.up 51,.up 51]
def referenceParams : List Assign := [.copy 52 51,.up 52,.up 52]

def publishHeader : Program :=
  Assign.before headerParams
    (Print.headerBits printer 51 50 11 52 53 23 93 94 ≫ₛ Assign.before referenceParams (markWidth 52 56))

private theorem model_at (v : Values 96) (c : Assign) (j : Slot) :
    c.model v j = if j = c.target then c.value v else v j := by
  by_cases h : j = c.target
  · subst j; simp [Assign.model]
  · simp [Assign.model,h]

private theorem header_fits_script (v : Values 96) (w : ℕ) (h : v 11+v 50+5 < 2^w) :
    Assign.fitsScript w headerParams v := by
  simp [headerParams,Assign.fitsScript,model_at,Assign.safe,Assign.target,Assign.addresses,
    Assign.value,mathScratch,Nat.add_assoc] at *
  repeat' constructor
  all_goals omega

private theorem ref_fits_script (v : Values 96) (w : ℕ) (h : v 51+2 < 2^w) :
    Assign.fitsScript w referenceParams v := by
  simp [referenceParams,Assign.fitsScript,model_at,Assign.safe,Assign.target,Assign.addresses,
    Assign.value,mathScratch,Nat.add_assoc] at *
  repeat' constructor
  all_goals omega

private theorem ref_value (v : Values 96) : Assign.values referenceParams v 52 = v 51+2 := by
  simp [referenceParams,Assign.values,model_at,Assign.target,Assign.value,Nat.add_assoc]

private theorem header_value (v : Values 96) : Assign.values headerParams v 51 = RowBridge.printedBound (v 11) (v 50) := by
  simp [headerParams,Assign.values,model_at,Assign.target,Assign.value,RowBridge.printedBound,Nat.add_assoc]

theorem publish_header_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96)
    (hv : Fits v w) (hw : 0 < w) (hn : 0 < v 11) (hf : v 23 < 2) (hB : v 11+v 50+5 < 2^w) :
    let B := RowBridge.printedBound (v 11) (v 50)
    ∃ z, Fits z w ∧ z 51 = B ∧ z 56 = 2^RowBridge.refWidth B-1 ∧ z 23 = 0 ∧
      (∀ j, j ∉ directoryTouched → j ∉ mathScratch → j ≠ 51 → z j = v j) ∧
      Changes publishHeader input w v (BookTape.headers B (v 50) 1 (v 11) (width (v 11)) ++
        pointBits (v 11) (RowBridge.points (v 11))) z := by
  let B := RowBridge.printedBound (v 11) (v 50)
  let written := BookTape.headers B (v 50) 1 (v 11) (width (v 11)) ++ pointBits (v 11) (RowBridge.points (v 11))
  let Answer (z : Values 96) := Fits z w ∧ z 51 = B ∧ z 56 = 2^RowBridge.refWidth B-1 ∧ z 23 = 0 ∧
    ∀ j, j ∉ directoryTouched → j ∉ mathScratch → j ≠ 51 → z j = v j
  suffices H : ∃ z, Answer z ∧ Changes publishHeader input w v written z by
    obtain ⟨z,⟨hz,hz51,hz56,hz23,hzK⟩,hzE⟩ := H
    exact ⟨z,hz,hz51,hz56,hz23,hzK,hzE⟩
  apply Assign.finish input w hw headerParams _ Answer written v v hv (fun _ _ => rfl) (header_fits_script v w hB)
  intro a ha haM
  have ha51 : a 51 = B := (haM 51 (by decide)).trans (header_value v)
  have haK (j : Slot) (hJ : j ∉ mathScratch) (h51 : j ≠ 51) : a j = v j := by
    rw [haM j hJ]
    simp [headerParams,Assign.values,model_at,Assign.target,Assign.value,h51]
  have haN : a 11 = v 11 := haK 11 (by decide) (by decide)
  have haT : a 50 = v 50 := haK 50 (by decide) (by decide)
  have haF : a 23 < 2 := (haK 23 (by decide) (by decide)).symm ▸ hf
  obtain ⟨b,hb,hb23,hbK,hbE⟩ := header_bits_changes input w a ha hw (haN.symm ▸ hn) haF
  rw [ha51,haN,haT] at hbE
  have hb51 : b 51 = B := (hbK 51 (by decide)).trans ha51
  have hbW : b 51+2 < 2^w := by rw [hb51]; simpa [B,RowBridge.printedBound,Nat.add_assoc] using hB
  have hC : ∃ z, Answer z ∧ Changes (Assign.before referenceParams (markWidth 52 56)) input w b [] z := by
    apply Assign.finish input w hw referenceParams _ Answer [] b b hb (fun _ _ => rfl) (ref_fits_script b w hbW)
    intro c hc hcM
    have hc52 : c 52 = B+2 := (hcM 52 (by decide)).trans ((ref_value b).trans (by rw [hb51]))
    have hcK (j : Slot) (hj : j ∉ mathScratch) (h52 : j ≠ 52) : c j = b j := by
      rw [hcM j hj]
      simp [referenceParams,Assign.values,model_at,Assign.target,Assign.value,h52]
    let z := Function.update c 56 (2^(c 52).size-1)
    have hpos : 0 < c 52 := by rw [hc52]; omega
    have hW : (c 52).size ≤ w := Nat.size_le.mpr (hc 52)
    have hzW : 2^(c 52).size-1 < 2^w :=
      (by have := Nat.two_pow_pos (c 52).size; omega : 2^(c 52).size-1 < 2^(c 52).size).trans_le
        (Nat.pow_le_pow_right (by decide) hW)
    have hz := updates_fit hc 56 _ hzW
    refine ⟨z,⟨hz,?_,?_,?_,?_⟩,marked_width_changes input w c hc (i:=52) (j:=56) (by decide) hpos⟩
    · simp [z,hcK 51 (by decide) (by decide),hb51]
    · simp [z,hc52,RowBridge.refWidth]
    · simp [z,hcK 23 (by decide) (by decide),hb23]
    · intro j hj hS h51
      have h52 : j ≠ 52 := fun e => hj (e.symm ▸ (by decide : (52 : Slot) ∈ directoryTouched))
      have h56 : j ≠ 56 := fun e => hj (e.symm ▸ (by decide : (56 : Slot) ∈ directoryTouched))
      simpa [z,h56] using (hcK j hS h52).trans ((hbK j hj).trans (haK j hS h51))
  obtain ⟨z,hz,hzE⟩ := hC
  refine ⟨z,hz,?_⟩
  simpa only [List.append_nil,written] using hbE.seq hzE

end Grid.Closed.Graph
