import Grid.ClosedCircuitGateBodyStep
import Grid.ClosedCircuitGateBand
import Grid.ClosedSeqRight

/-! Read back the reference pairs of the two AND branches. Their words
are bounded by the current circuit size, including at the band edges. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Guard
open Graph (Slot)
variable {S n T w k : ℕ} {emit polarity : Bool}

abbrev B (n T : ℕ) := band n T

private theorem ref_kept {v u : Values 96} {t : Fin (T+1)} {d : Slot} (hd : d = 18 ∨ d = 19)
    (H : ReferenceBank S (B n T) T t v) (h : Except v u (neighborsTouched d)) :
    ReferenceBank S (B n T) T t u := by
  have K : ∀ a ∈ ([25,7,6,5] : List Slot), a ∉ neighborsTouched d := by
    rcases hd with rfl|rfl <;> decide
  exact ⟨(h _ (K 25 (by decide))).trans H.step,(h _ (K 7 (by decide))).trans H.layer,
    (h _ (K 6 (by decide))).trans H.point,(h _ (K 5 (by decide))).trans H.slots⟩

theorem gate_and_zero (x : List Bool) (C : LocalModel S (B n T))
    (t : Fin (T+1)) (p : Fin (B n T)) (s : Fin S) (j : Fin (triples S))
    (left center : Fin S) (hLeft : C.left p = movedPosition n T p .left) (v : Values 96)
    (hw : 0 < w) (hm : gateCount S (B n T) T < 2^w) (hb : C.blank.val < 2^w)
    (H : ReferenceBank S (B n T) T t v) (hp : v 26 = p.val) (hl : v 31 = left.val) (hc : v 32 = center.val) :
    let i := bodyId t p s (branchSlot j 0)
    let G := Gate.both (C.readId (previousTime t) (C.left p) left) (C.readId (previousTime t) (some p) center)
    GateInput emit polarity k w i G v →
      GateOutput x emit polarity k w i G v
        (leftRef 18 31 C.blank.val ≫ₛ previousRef 19 26 32 ≫ₛ gate emit polarity 2) := by
  intro i G A
  let l := C.readId (previousTime t) (C.left p) left
  have hL : v 26 ≠ 0 → priorAt v (v 26-1) 31 < 2^w := by
    intro h
    have H := left_value H C p left 31 hl hLeft
    simp only [hp] at h
    rw [if_neg h] at H
    exact (by rw [hp,H]; exact l.isLt.trans hm)
  obtain ⟨u,hu,hu40,hu92,hu18,huK,huE⟩ := left_eval x w hw v A.fits A.flag40 A.flag92 C.blank.val hb hL
  have hu18' : u 18 = l.val := hu18.trans (hp.symm ▸ left_value H C p left 31 hl hLeft)
  have keepU := kept.ofExcept huK (by decide : ∀ j ∈ liveSlots, j ∉ neighborsTouched 18)
  have hU := A.carry hu keepU hu40 hu92
  apply GateOutput.prepend huE keepU
  have K := ref_kept (Or.inl rfl) H huK
  have cp₀ : u 26 = p.val := (huK 26 (by decide)).trans hp
  have ca₀ : u 32 = center.val := (huK 32 (by decide)).trans hc
  let c := C.readId (previousTime t) (some p) center
  have hC : prior u 26 32 = c.val := by
    change priorAt u (u 26) 32 = (bodyId (previousTime t) p center (lastSlot S)).val
    rw [cp₀]
    exact priorAt_value K p center 32 ca₀
  obtain ⟨z,hz,hz92,hz19,hzK,hzE⟩ := previous_eval x w hw u hu hu92 19 26 32 (Or.inr rfl)
    (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (hC.symm ▸ c.isLt.trans hm)
  have keepZ := kept.ofExcept hzK (by decide : ∀ j ∈ liveSlots, j ∉ previousTouched 19)
  have hZ := hU.carry hz keepZ ((hzK 40 (by decide)).symm ▸ hu40) hz92
  apply GateOutput.prepend hzE keepZ
  exact hZ.issue ⟨(hzK 18 (by decide)).trans hu18',hz19.trans hC⟩

theorem gate_and_one (x : List Bool) (C : LocalModel S (B n T))
    (t : Fin (T+1)) (p : Fin (B n T)) (s : Fin S) (j : Fin (triples S))
    (right : Fin S) (hRight : C.right p = movedPosition n T p .right) (v : Values 96)
    (hw : 0 < w) (hm : gateCount S (B n T) T < 2^w) (hb : C.blank.val < 2^w)
    (H : ReferenceBank S (B n T) T t v) (hp : v 26 = p.val) (hr : v 33 = right.val) (hB : v 3 = B n T) :
    let i := bodyId t p s (branchSlot j 1)
    let G := Gate.both (bodyId t p s (branchSlot j 0)) (C.readId (previousTime t) (C.right p) right)
    GateInput emit polarity k w i G v →
      GateOutput x emit polarity k w i G v
        (Graph.cp 18 17 ≫ₛ Graph.dec 18 ≫ₛ rightRef 19 33 C.blank.val ≫ₛ gate emit polarity 2) := by
  intro i G A
  let a := Function.update v 18 (v 17)
  let u := Function.update v 18 (v 17-1)
  have ha := updates_fit A.fits 18 _ (A.fits 17)
  have hu := updates_fit A.fits 18 (v 17-1) ((Nat.sub_le ..).trans_lt (A.fits 17))
  have hA := Graph.cp_changes (.start x) w v 18 17
  have hU := dec_changes (.start x) w a ha 18
  rw [show a 18 = v 17 by simp [a],show Function.update a 18 (v 17-1) = u from Function.update_idem ..] at hU
  have huK : Except v u [18] := by intro j hj; simp [u,show j ≠ 18 by simpa using hj]
  let keepU := kept.ofExcept huK (by decide : ∀ j ∈ liveSlots, j ∉ ([18] : List Slot))
  have hu40 : u 40 < 2 := (huK 40 (by decide)).symm ▸ A.flag40
  have hu92 : u 92 < 2 := (huK 92 (by decide)).symm ▸ A.flag92
  have huI := A.carry hu keepU hu40 hu92
  apply GateOutput.prepend hA (kept.ofExcept (show Except v a [18] by
    intro j hj; simp [a,show j ≠ 18 by simpa using hj]) (by decide))
  apply GateOutput.prepend hU (kept.ofExcept (show Except a u [18] by
    intro j hj; simp [a,u,show j ≠ 18 by simpa using hj]) (by decide))
  have Ku : ReferenceBank S (B n T) T t u := by
    exact ⟨(huK 25 (by decide)).trans H.step,(huK 7 (by decide)).trans H.layer,
      (huK 6 (by decide)).trans H.point,(huK 5 (by decide)).trans H.slots⟩
  have h26 : u 26 = p.val := (huK 26 (by decide)).trans hp
  have h33 : u 33 = right.val := (huK 33 (by decide)).trans hr
  have h3 : u 3 = B n T := (huK 3 (by decide)).trans hB
  let dest := C.readId (previousTime t) (C.right p) right
  have hV : (if u 26+1 = u 3 then (decide (u 33 = C.blank.val)).toNat else priorAt u (u 26+1) 33) = dest.val := by
    rw [h26,h3]
    exact right_value Ku C p right 33 h33 hRight
  have hX : u 26+1 ≠ u 3 → priorAt u (u 26+1) 33 < 2^w := by
    intro h
    rw [if_neg h] at hV
    exact hV.symm ▸ dest.isLt.trans hm
  obtain ⟨z,hz,hz40,hz92,hz19,hzK,hzE⟩ := right_eval x w hw u hu hu40 hu92
    (h26.symm ▸ h3.symm ▸ p.isLt) C.blank.val hb hX
  let keepZ := kept.ofExcept hzK (by decide : ∀ j ∈ liveSlots, j ∉ neighborsTouched 19)
  have hZ := huI.carry hz keepZ hz40 hz92
  apply GateOutput.prepend hzE keepZ
  apply hZ.issue
  refine ⟨?_,hz19.trans hV⟩
  rw [hzK 18 (by decide)]
  have hI : i.val-1 = (bodyId t p s (branchSlot j 0)).val := by
    dsimp only [i]
    rw [bodyId_value,bodyId_value,branchSlot_value,branchSlot_value]
    let base := t.val*(B n T*(S*slots S))+p.val*(S*slots S)+s.val*slots S
    change (base+(1+3*j.val+1)+2)-1 = base+(1+3*j.val+0)+2
    rw [show base+(1+3*j.val+1)+2 = base+(1+3*j.val+0)+2+1 by omega,Nat.add_sub_cancel]
  simpa [u,A.index] using hI

end Grid.Closed.Circuit
