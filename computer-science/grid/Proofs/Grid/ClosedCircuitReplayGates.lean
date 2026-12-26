import Grid.ClosedCircuitReplayPreamble

/-! Ascending circuit gate indices, retaining the actual output
sequence of the supplied closed gate instruction. -/
namespace Grid.Closed.Circuit
open Register Code Macro Complexity.Stream TimeCircuit
open Graph (Slot sendRows sendCount ReplayLoop)

def GateAction (bits : List Bool) (C : Complexity.Guard.Circuit m) (polarity emit : Bool) (k w : ℕ)
    (I : Values 96 → Prop) (p : Graph.Program) : Prop :=
  ∀ v, Fits v w → GateReady I emit k v → v 20 < 2 →
    ∀ i : Fin m, v 17 = i.val →
      v 50+sendCount emit [gateRecord polarity i (C.gate i)] < 2^w →
      ∃ z, Fits z w ∧ GateReady I emit k z ∧ z 17 = v 17 ∧ z 20 < 2 ∧
        z 50 = v 50+sendCount emit [gateRecord polarity i (C.gate i)] ∧
        Changes p (.start bits) w v (sendRows emit k (m+3) [gateRecord polarity i (C.gate i)]) z

private def gateCompare : Comparison 96 := ⟨![20,93,94],by decide⟩
private instance (i : Slot) : Decidable (gateCompare.Other i) := by unfold gateCompare Comparison.Other; infer_instance

def gateLoop : ReplayLoop 96 := ⟨⟨17,10,gateCompare,by decide,by decide,by decide⟩,50,by decide,by decide⟩

private instance (j : Slot) : Decidable (gateLoop.range.cmp.Other j) :=
  inferInstanceAs (Decidable (gateCompare.Other j))

private def gateSlots : List Slot := fixedSlots ++ [23,40,56,92]

private theorem retain_gates {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    {emit : Bool} {k : ℕ} {v u : Values 96} (h : GateReady I emit k v)
    (keep : ∀ j ∈ gateSlots, u j = v j) : GateReady I emit k u :=
  ⟨h.1.kept spec (fun j hj => keep j (List.mem_append.mpr (Or.inl hj))) (keep 56 (by decide))
    (keep 40 (by decide)) (keep 92 (by decide)),(keep 23 (by decide)).symm ▸ h.2⟩

private theorem gates_stable {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    (emit : Bool) (k : ℕ) : gateLoop.range.Stable (fun _ => GateReady I emit k) := by
  intro _ v z h hI
  have H : ∀ j : Slot, j ∈ gateSlots → j ≠ gateLoop.range.cur ∧ gateLoop.range.cmp.Other j := by decide
  exact retain_gates spec hI (fun j hj => h j (H j hj).1 (H j hj).2)

private theorem gates_poll {I : Values 96 → Prop} (C : Complexity.Guard.Circuit m) (spec : ReplayLayout I m C.out.val)
    (bits : List Bool) (polarity emit : Bool) (k w : ℕ) (p : Graph.Program)
    (action : GateAction bits C polarity emit k w I p) :
    gateLoop.Polled emit k (m+3) m (GateReady I emit k) (issueGate C polarity) p (.start bits) w := by
  intro v hv hI _ hi hf hc
  change v 17 < m at hi
  change v 50+sendCount emit (issueGate C polarity (v 17)) < 2^w at hc
  let i : Fin m := ⟨v 17,hi⟩
  have hI0 : issueGate C polarity (v 17) = [gateRecord polarity i (C.gate i)] := by
    rw [issueGate,dif_pos hi]
  obtain ⟨z,hz,hzI,hz17,hz20,hz50,hzE⟩ := action v hv hI hf i rfl (by simpa only [hI0] using hc)
  exact ⟨z,hz,hzI,spec.gates z hzI.1.1,hz17,hz20,hI0.symm ▸ hz50,hI0.symm ▸ hzE⟩

def gateSweepCode (p : Graph.Program) : Graph.Program := erase 17 ≫ₛ gateLoop.range.program p

def gateSweepEvents (C : Complexity.Guard.Circuit m) (polarity : Bool) : List Record :=
  Graph.replayPrefix (issueGate C polarity) m

theorem gates_changes {I : Values 96 → Prop} (C : Complexity.Guard.Circuit m) (spec : ReplayLayout I m C.out.val)
    (bits : List Bool) (polarity emit : Bool) (k w : ℕ) (hw : 0 < w) (p : Graph.Program)
    (action : GateAction bits C polarity emit k w I p) (v : Values 96) (hv : Fits v w) (hI : Ready I emit k v)
    (hC : v 50+sendCount emit (gateSweepEvents C polarity) < 2^w) :
    ∃ z, Fits z w ∧ Ready I emit k z ∧ z 50 = v 50+sendCount emit (gateSweepEvents C polarity) ∧
      Changes (gateSweepCode p) (.start bits) w v (sendRows emit k (m+3) (gateSweepEvents C polarity)) z := by
  let src := Grid.Closed.Tape.start bits
  let a := Function.update v 17 0
  have ha := updates_fit hv 17 0 (Nat.two_pow_pos w)
  have he : ∀ j ∈ gateSlots, a j = v j := by
    intro j h
    have H : ∀ j : Slot, j ∈ gateSlots → j ≠ 17 := by decide
    simp [a,H _ h]
  have haI : GateReady I emit k a := retain_gates spec ⟨hI.1.1,hI.2⟩ he
  have hA : a gateLoop.range.cur = 0 := by change a 17 = 0; simp [a]
  have hF : a gateLoop.range.cmp.flag < 2 := by change a 20 < 2; simpa [a] using hI.1.2
  obtain ⟨z,hz,hzI,_,_,hz20,hz50,hzE⟩ := gateLoop.program_changes emit k (m+3) m _ (gates_stable spec emit k)
    _ _ src w hw (gates_poll C spec bits polarity emit k w p action) a ha haI hA (spec.gates a haI.1.1) hF
    (by change a 50+sendCount emit (gateSweepEvents C polarity) < 2^w; simpa [a] using hC)
  have hZero : z 20 = 0 := hz20
  exact ⟨z,hz,⟨⟨hzI.1,by simp [hZero]⟩,hzI.2⟩,by simpa [a,gateLoop] using hz50,(erase_changes src w v 17).seq hzE⟩

theorem replay_gate_changes {I : Values 96 → Prop} (C : Complexity.Guard.Circuit m) (spec : ReplayLayout I m C.out.val)
    (bits : List Bool) (polarity emit : Bool) (k w : ℕ) (hw : 0 < w) (hk : k ≤ w) (p : Graph.Program)
    (hSize : m+3 < 2^w) (h4 : 4 ≤ 2^w)
    (action : GateAction bits C polarity emit k w I p) (v : Values 96) (hv : Fits v w) (hI : Ready I emit k v)
    (hC : v 50+sendCount emit (recordsCircuit polarity C) < 2^w) :
    ∃ z, Fits z w ∧ Ready I emit k z ∧ z 50 = v 50+sendCount emit (recordsCircuit polarity C) ∧
      Changes (preambleCode emit polarity ≫ₛ gateSweepCode p) (.start bits) w v
        (sendRows emit k (m+3) (recordsCircuit polarity C)) z := by
  have H : recordsCircuit polarity C = preambleEvents m C.out.val polarity ++ gateSweepEvents C polarity :=
    (events_eq C polarity).symm
  rw [H,Graph.sendCount_append] at hC
  obtain ⟨a,ha,haI,ha50,haE⟩ := preamble_changes spec bits emit polarity k w hw hk hSize h4 C.out.isLt v hv hI (by omega)
  obtain ⟨z,hz,hzI,hz50,hzE⟩ := gates_changes C spec bits polarity emit k w hw p action a ha haI (by omega)
  refine ⟨z,hz,hzI,?_,?_⟩
  · rw [H,Graph.sendCount_append]
    omega
  · rw [H,Graph.sendRows_append]
    exact haE.seq hzE

end Grid.Closed.Circuit
