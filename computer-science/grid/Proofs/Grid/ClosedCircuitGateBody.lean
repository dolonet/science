import Grid.ClosedCircuitGateBodyCases
import Grid.ClosedCircuitGateBodyMiddle
import Grid.ClosedCircuitWireGates

/-! Read back the fixed closed gate program at every positive-time
body address and at every initial-layer address. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Guard
open Graph (Slot)

abbrev clockAt {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (x : List Bool) :=
  time P.coefficient P.degree x.length

private theorem gate_slot_zero (S : ℕ) : (baseSlot S).val = 0 := rfl

theorem body_gate_eval {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (emit polarity : Bool) (k : ℕ)
    (v : Values 96) (t : Fin (clockAt P bits+1)) (p : Fin (InputBand bits P.encode (clockAt P bits)))
    (a₀ : Fin (S q a)) (s : Fin (slots (S q a))) (hR : sourceInvariant P bits v) :
    let T := clockAt P bits
    let C := P.deterministic.bandModel (bits.map P.encode) T
    let w := physicalWidth P bits.length
    let i := bodyId t p a₀ s
    let g := TimeCircuit.bodyGate C t p a₀ s
    GateInput emit polarity k w i g v →
      GateOutput bits emit polarity k w i g v (bodyGate P.deterministic P.encode emit polarity) := by
  intro T C w i g A
  let S₀ := S q a
  let B₀ := InputBand bits P.encode T
  have hw : 0 < w := Nat.mul_pos (by unfold scale; omega) (Nat.size_pos.mpr (by omega))
  have cap := (control_gate_bound S₀ P.coefficient P.degree bits.length).trans_lt (control_fits P bits.length)
  have mCap : gateCount S₀ B₀ T+4 < 2^w := by simpa only [B₀,InputBand,List.length_map] using cap
  have hm : gateCount S₀ B₀ T < 2^w := (Nat.le_add_right ..).trans_lt mCap
  have hS : 0 < S₀ := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < B₀ := by simp [B₀,InputBand,band]
  have hT : v 2 = T := hR.clock
  have Bval : v 3 = B₀ := by simpa only [B₀,InputBand,List.length_map] using hR.band
  have vL : v 7 = B₀*(S₀*slots S₀) := by simpa only [B₀,InputBand,List.length_map] using hR.layer
  have hS' : S₀ < 2^w := (layout_words hS hB _ (by simp)).trans_lt mCap
  have hslots : slots S₀ < 2^w := (layout_words hS hB _ (by simp)).trans_lt mCap
  have htcap : triples S₀ < 2^w := by
    have H : triples S₀ ≤ slots S₀ := by unfold slots; omega
    exact H.trans_lt hslots
  have hSq : S₀*S₀ < 2^w :=
    (Nat.le_mul_of_pos_left (S₀*S₀) hS).trans_lt htcap
  obtain ⟨u,hu,hu92,hu25,hu26,hu27,hu28,huK,huE⟩ := bodyFields_eval bits w hw v A.fits A.flag92
  have vKeep : Except v u (scratch++bodyTouched) := by
    intro j h
    rw [List.mem_append,not_or] at h
    exact huK _ h.1 h.2
  have uLive := kept.ofExcept vKeep (by decide : ∀ j ∈ liveSlots, j ∉ scratch++bodyTouched)
  have hu40 : u 40 < 2 := (vKeep 40 (by decide)).symm ▸ A.flag40
  have U := A.carry hu uLive hu40 hu92
  unfold bodyGate
  apply GateOutput.prepend huE uLive
  apply GateOutput.zero_branch hu 25
  simp only [A.index,vL,hR.stride,hR.slotCount] at hu25 hu26 hu27 hu28
  obtain ⟨e25,e26,e27,e28⟩ := decode_bodyId t p a₀ s
  rw [e25] at hu25
  rw [e26] at hu26
  rw [e27] at hu27
  rw [e28] at hu28
  rw [hu25]
  by_cases ht : t.val = 0
  · rw [if_pos ht]
    have I : GateInput emit polarity k w i (.const (decide (C.initial p = a₀))) u := by
      simpa only [g,TimeCircuit.bodyGate,if_pos ht] using U
    have J := initial_gate P.deterministic t p a₀ s u hw hS'.le ((vKeep 2 (by decide)).trans hT) hu26 hu27 I
    simpa only [g,TimeCircuit.bodyGate,if_pos ht] using J
  · rw [if_neg ht]
    apply GateOutput.zero_branch hu 28
    rw [hu28]
    cases hslot : (slotIndex S₀).symm s with
    | inl l =>
      have Hs : s = baseSlot S₀ := by
        have hl : l = 0 := Subsingleton.elim _ _
        unfold baseSlot
        rw [← hl,← hslot,Equiv.apply_symm_apply]
      rw [Hs,gate_slot_zero,if_pos rfl]
      have I : GateInput emit polarity k w i (.const false) u := by
        simpa only [g,TimeCircuit.bodyGate,if_neg ht,hslot] using U
      simpa only [g,TimeCircuit.bodyGate,if_neg ht,hslot,kind] using I.issue (x:=bits) trivial
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      have Hs : s = branchSlot j f := by
        unfold branchSlot
        rw [← hslot,Equiv.apply_symm_apply]
      have Hpos : s.val ≠ 0 := by rw [Hs,branchSlot_value]; omega
      rw [if_neg Hpos]
      have hMul : u 4*u 4 < 2^w := by rwa [vKeep 4 (by decide),hR.symbols]
      obtain ⟨z,hz,hz92,h29,h30,h31,h32,h33,hzK,hzE⟩ := tripleFields_eval bits w hw u hu hu92 hMul
      have zKeep : Except u z (scratch++tripleTouched) := by
        intro j h
        rw [List.mem_append,not_or] at h
        exact hzK _ h.1 h.2
      have zLive := kept.ofExcept zKeep (by decide : ∀ j ∈ liveSlots, j ∉ scratch++tripleTouched)
      have hz40 := (zKeep 40 (by decide)).symm ▸ hu40
      have Z := U.carry hz zLive hz40 hz92
      apply GateOutput.prepend hzE zLive
      have u24 : u 24 = 3 := (vKeep 24 (by decide)).trans hR.radix
      have u4 : u 4 = S₀ := (vKeep 4 (by decide)).trans hR.symbols
      rw [hu28,Hs,u24] at h29 h30 h31 h32 h33
      obtain ⟨deJ,deF⟩ := decode_branchSlot j f
      rw [deJ] at h29 h31 h32 h33
      rw [deF] at h30
      rcases hTriple : (tripleIndex S₀).symm j with ⟨l,c,b⟩
      have eJ : j = tripleIndex S₀ (l,c,b) := by
        rw [← hTriple,Equiv.apply_symm_apply]
      have dh := decode_tripleIndex l c b
      dsimp only at dh
      rw [u4,eJ,dh.1] at h31
      rw [u4,eJ,dh.2.1] at h32
      rw [u4,eJ,dh.2.2] at h33
      have pr : ReferenceBank S₀ B₀ T t z := by
        refine ⟨(zKeep 25 (by decide)).trans hu25,?_,?_,?_⟩
        · exact (zKeep 7 (by decide)).trans ((vKeep 7 (by decide)).trans vL)
        · exact (zKeep 6 (by decide)).trans ((vKeep 6 (by decide)).trans hR.stride)
        · exact (zKeep 5 (by decide)).trans ((vKeep 5 (by decide)).trans hR.slotCount)
      have h26 := (zKeep 26 (by decide)).trans hu26
      have h27 := (zKeep 27 (by decide)).trans hu27
      have h15 := (zKeep 15 (by decide)).trans ((vKeep 15 (by decide)).trans hR.one)
      have h3 := (zKeep 3 (by decide)).trans ((vKeep 3 (by decide)).trans Bval)
      have mid : nextSymbol P.deterministic j = C.update l c b := by
        simp [nextSymbol,S,symbolCount,S₀,hTriple,C,Deterministic.bandModel]
      have hEarlier : C.left p = movedPosition (bits.map P.encode).length T p .left := rfl
      have hLater : C.right p = movedPosition (bits.map P.encode).length T p .right := rfl
      have hgs : g = localGate C t p a₀ j f := by simp only [g,TimeCircuit.bodyGate,if_neg ht,hslot]
      rw [hgs] at Z ⊢
      apply GateOutput.zero_branch hz 30
      fin_cases f
      · have I : GateInput emit polarity k w (bodyId t p a₀ (branchSlot j 0))
            (.both (C.readId (previousTime t) (C.left p) l) (C.readId (previousTime t) (some p) c)) z := by
          simpa [i,Hs,localGate,hTriple] using Z
        rw [if_pos h30]
        simpa [i,Hs,localGate,hTriple] using gate_and_zero bits C t p a₀ j l c hEarlier z hw hm
          (C.blank.isLt.trans hS') pr h26 h31 h32 I
      · have hf : z 30 = 1 := h30
        rw [if_neg (by omega : z 30 ≠ 0)]
        have I : GateInput emit polarity k w (bodyId t p a₀ (branchSlot j 1))
            (if C.update l c b = a₀ then .both (bodyId t p a₀ (branchSlot j 0))
              (C.readId (previousTime t) (C.right p) b) else .const false) z := by
          simpa [i,Hs,localGate,hTriple] using Z
        simpa [i,Hs,localGate,hTriple] using middle_gate P.deterministic bits C t p a₀ j l c b mid hLater z hw hm
          hS' htcap pr h26 h27 h29 hf h15 h33 h3 _ I
      · have hf : z 30 = 2 := h30
        rw [if_neg (by omega : z 30 ≠ 0)]
        -- The comparison on the remaining branch is false, and preserves every gate input.
        obtain ⟨y,hy,hy40,hyK,hyE⟩ := test_equal bits w hw z hz hz40 (a:=30) (b:=15)
          (by unfold cmpSafe; decide) (by unfold cmpSafe; decide)
        let keep := kept.ofExcept hyK (by decide : ∀ j ∈ liveSlots, j ∉ compareTouched)
        have hy40' : y 40 = false.toNat := by simpa [hf,h15] using hy40
        have Y := Z.carry hy keep (hy40'.symm ▸ flag_lt_two false) ((hyK 92 (by decide)).symm ▸ hz92)
        apply GateOutput.prepend hyE keep
        apply GateOutput.bit_branch hw 40 false hy40'
        have I : GateInput emit polarity k w (bodyId t p a₀ (branchSlot j 2))
            (.either (bodyId t p a₀ (prevSlot j)) (bodyId t p a₀ (branchSlot j 1))) y := by
          simpa [i,Hs,localGate,hTriple] using Y
        simpa [i,Hs,localGate,hTriple] using or_gate bits hw t p a₀ j y I

end Grid.Closed.Circuit
