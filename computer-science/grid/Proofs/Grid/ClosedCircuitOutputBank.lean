import Grid.ClosedCircuitReplayGates

/-! Connect the closed circuit's two gate replays to the derived
BookTape header and the exact binary row stream. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.Stream
open Graph (rowCount sendCount sendRows publishHeader directoryTouched mathScratch)

def outputBound (C : Complexity.Guard.Circuit m) (polarity : Bool) :=
  RowBridge.printedBound (m+3) (rowCount (recordsCircuit polarity C))

def outputTape (C : Complexity.Guard.Circuit m) (polarity : Bool) :=
  BookTape.tape (outputBound C polarity) (m+3) (RowBridge.points (m+3))
    (RowBridge.rows (m+3) (recordsCircuit polarity C))

theorem outputTape_eq (C : Complexity.Guard.Circuit m) (polarity : Bool) :
    let rs := RowBridge.rows (m+3) (recordsCircuit polarity C)
    outputTape C polarity = BookTape.tape (RowBridge.printedBound (m+3) rs.length) (m+3) (RowBridge.points (m+3)) rs := by
  simp only [outputTape,outputBound,Graph.rowCount,RowBridge.rows,List.length_map]

def writeFromBank (count draw : Graph.Program) (polarity : Bool) : Graph.Program :=
  (preambleCode false polarity ≫ₛ gateSweepCode count) ≫ₛ publishHeader ≫ₛ
    (preambleCode true polarity ≫ₛ gateSweepCode draw)

private theorem ready_after_header {I : Values 96 → Prop} {m out : ℕ} (spec : ReplayLayout I m out)
    {v z : Values 96} {k : ℕ} (h : Ready I false 0 v)
    (hMask : z 56 = 2^k-1) (h23 : z 23 = 0)
    (keep : ∀ j, j ∉ directoryTouched → j ∉ mathScratch → j ≠ 51 → z j = v j) : Ready I true k z := by
  have H : ∀ j : Graph.Slot, j ∈ fixedSlots → j ∉ directoryTouched ∧ j ∉ mathScratch ∧ j ≠ 51 := by decide
  have hK (j : Graph.Slot) (h : j ∉ directoryTouched ∧ j ∉ mathScratch ∧ j ≠ 51) : z j = v j :=
    keep j h.1 h.2.1 h.2.2
  exact ⟨⟨⟨spec.fixed v z h.1.1.1 (fun j hj => hK j (H j hj)),fun _ => hMask,
    (hK 40 (by decide)).symm ▸ h.1.1.2.2.1,(hK 92 (by decide)).symm ▸ h.1.1.2.2.2⟩,
    (hK 20 (by decide)).symm ▸ h.1.2⟩,by simp [h23]⟩

theorem write_bank_changes {I : Values 96 → Prop} (C : Complexity.Guard.Circuit m) (spec : ReplayLayout I m C.out.val)
    (bits : List Bool) (polarity : Bool) (w : ℕ) (hw : 0 < w) (count draw : Graph.Program)
    (hSize : m+3+rowCount (recordsCircuit polarity C)+5 < 2^w)
    (hcount : GateAction bits C polarity false 0 w I count)
    (hdraw : GateAction bits C polarity true (RowBridge.refWidth (outputBound C polarity)) w I draw)
    (v : Values 96) (hv : Fits v w) (hI : Ready I false 0 v) (hv50 : v 50 = 0) :
    ∃ z, Fits z w ∧ Changes (writeFromBank count draw polarity) (.start bits) w v (outputTape C polarity) z := by
  let ns := m+3
  let R := recordsCircuit polarity C
  let k := RowBridge.refWidth (outputBound C polarity)
  have hS : ns < 2^w := by omega
  have h4 : 4 ≤ 2^w := by omega
  obtain ⟨a,ha,haI,ha50,haE⟩ := replay_gate_changes C spec bits polarity false 0 w hw (Nat.zero_le _) count
    hS h4 hcount v hv hI (by simpa only [hv50,sendCount,if_false,zero_add] using (show rowCount (recordsCircuit polarity C) < 2^w by omega))
  have haT : a 50 = rowCount R := by simpa only [hv50,sendCount,if_false,zero_add] using ha50
  have haN : a 11 = ns := spec.cells a haI.1.1.1
  obtain ⟨b,hb,_,hb56,hb23,hbK,hbE⟩ := Graph.publish_header_changes (.start bits) w a ha hw
    (haN.symm ▸ (by dsimp [ns]; omega : 0 < ns)) haI.2 (by rwa [haT,haN])
  rw [haN,haT] at hb56 hbE
  have hbI := ready_after_header spec haI hb56 hb23 hbK
  have hk : k ≤ w := by
    change CircuitRun.binarySize (outputBound C polarity+2) ≤ w
    rw [CircuitRun.binarySize_spec]
    exact Nat.size_le.mpr (by simpa only [outputBound,RowBridge.printedBound,Nat.add_assoc] using hSize)
  obtain ⟨z,hz,_,_,hzE⟩ := replay_gate_changes C spec bits polarity true k w hw hk draw
    hS h4 hdraw b hb hbI (by simpa only [sendCount,if_true,Nat.add_zero] using hb 50)
  refine ⟨z,hz,?_⟩
  have H := haE.seq (hbE.seq hzE)
  simpa only [writeFromBank,outputTape,outputBound,BookTape.tape,RowBridge.rows,List.length_map,
    ← show rowCount R = (R.bind rawRecord).length from rfl,sendRows,if_true,if_false,
    Graph.rawRows,List.nil_append,List.append_assoc,RowBridge.refWidth_eq,k,ns,R] using H

end Grid.Closed.Circuit
