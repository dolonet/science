import Grid.ClosedPublishHeader
import Grid.LBankFill

/-! The configured graph writer runs entirely on a finite bank. The
short measuring tape is aligned before the two published replay passes. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

def graphWire (M : LogGraph.Machine q a) (bits : List Bool) : List Bool :=
  let n := vertexCount M bits.length+3
  let rs := RowBridge.rows n (signedRecords M bits.get)
  BookTape.tape (RowBridge.printedBound n rs.length) n (RowBridge.points n) rs

def wireProgram (M : LogGraph.Machine q a) : Program :=
  withFrame 0 (scale M) (setup M ≫ₛ LBank.align 1 0 ≫ₛ replay false M ≫ₛ publishHeader ≫ₛ replay true M)

private theorem normalize_boot (M : LogGraph.Machine q a) (bits : List Bool) (v : Values 96)
    (hz : v 0 = 0) :
    Eval (LBank.align 1 0) (paddedBank bits (initialWidth M bits.length) v) []
      (bank (.start bits) (initialWidth M bits.length) v) := by
  let w := initialWidth M bits.length
  have hw : (bits.length+2).size ≤ w :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_left 24 _))
  have hl : (shortWord bits).length ≤ (digits w (v 1)).length := by
    simpa only [digits_length,show (shortWord bits).length = (bits.length+2).size from (bootstrap_digits bits).2] using hw
  have h := LBank.align_eval (bank (.start bits) w v) (i:=1) (j:=0) (by decide) (digits w (v 1)) (shortWord bits) hl
  have z : List.replicate (digits w (v 1)).length false = digits w (v 0) := by
    rw [digits_length,hz]
    exact digits_of_value (List.length_replicate w false) (little_zeros w)
  rwa [z,setWord_eq (bank_AtWord (.start bits) w v 1),setWord_eq (bank_AtWord (.start bits) w v 0)] at h

private theorem initial_guarded (M : LogGraph.Machine q a) (bits : List Bool) (v : Values 96)
    (hC : Configured M bits.length v) (h : ∀ j, j ∉ configureTouched → v j = BootValues bits j) :
    Guarded M bits.length false 0 v :=
  ⟨⟨⟨hC,h 14 (by decide),fun e => Bool.noConfusion e⟩,
    by simp [RemainingFlags,h 19 (by decide),h 20 (by decide),h 21 (by decide),h 40 (by decide),
      h 41 (by decide),h 92 (by decide),BootValues]⟩,
    by simp [h 23 (by decide),BootValues]⟩

private theorem header_guarded {M : LogGraph.Machine q a} {n : ℕ} {v u : Values 96} {k : ℕ}
    (h : Guarded M n false 0 v) (hMask : u 56 = 2^k-1) (h23 : u 23 = 0)
    (keep : ∀ j, j ∉ directoryTouched → j ∉ mathScratch → j ≠ 51 → u j = v j) :
    Guarded M n true k u := by
  have hk (j : Slot) (hJ : j ∉ directoryTouched ∧ j ∉ mathScratch ∧ j ≠ 51) : u j = v j :=
    keep j hJ.1 hJ.2.1 hJ.2.2
  have hb : Configured M n u := by
    simpa only [Configured,PairRegisters,Radices,hk 2 (by decide),hk 5 (by decide),hk 6 (by decide),hk 7 (by decide),
      hk 8 (by decide),hk 9 (by decide),hk 10 (by decide),hk 11 (by decide),hk 12 (by decide),hk 13 (by decide)] using h.1.1.1
  have hf : RemainingFlags u := by
    simpa only [RemainingFlags,hk 19 (by decide),hk 20 (by decide),hk 21 (by decide),hk 40 (by decide),
      hk 41 (by decide),hk 92 (by decide)] using h.1.2
  exact ⟨⟨⟨hb,(hk 14 (by decide)).trans h.1.1.2.1,fun _ => hMask⟩,hf⟩,by simp [h23]⟩

theorem wire_eval (M : LogGraph.Machine q a) (bits : List Bool) :
    let w := initialWidth M bits.length
    ∃ z, Fits z w ∧ Eval (wireProgram M) (Store.start 96 bits) (graphWire M bits) (bank (.start bits) w z) := by
  let w := initialWidth M bits.length
  let n := vertexCount M bits.length+3
  let R := signedRecords M bits.get
  let B := RowBridge.printedBound n (rowCount R)
  let k := RowBridge.refWidth B
  have hF : n+rowCount R+5 < 2^w := header_fits M bits
  have hRows : n < 2^w := by omega
  have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at hRows; dsimp [n] at hRows; omega)
  have hk : k ≤ w := by
    change CircuitRun.binarySize (B+2) ≤ w
    rw [CircuitRun.binarySize_spec]
    exact Nat.size_le.mpr (by simpa only [B,RowBridge.printedBound,Nat.add_assoc] using hF)
  have cap := mainBounds M bits.length w hRows
  obtain ⟨v,hv,hvC,hvK,hvE⟩ := setup_eval M bits
  have hAlign := normalize_boot M bits v (hvK 0 (by decide))
  have hvI := initial_guarded M bits v hvC hvK
  have hv50 : v 50 = 0 := hvK 50 (by decide)
  obtain ⟨a,ha,haI,ha50,haE⟩ := replay_changes M bits false 0 w hw (Nat.zero_le _) cap v hv hvI
    (by simpa only [hv50,sendCount,if_false,zero_add] using (show rowCount R < 2^w by omega))
  have haT : a 50 = rowCount R := by simpa [hv50,sendCount,R] using ha50
  have haN : a 11 = n := haI.1.1.1.2.2.1
  obtain ⟨b,hb,hb51,hb56,hb23,hbK,hbE⟩ := publish_header_changes (.start bits) w a ha hw
    (haN.symm ▸ (by dsimp [n]; omega : 0 < n)) haI.2 (by rwa [haT,haN])
  rw [haN,haT] at hb51 hb56 hbE
  have hbI := header_guarded haI hb56 hb23 hbK
  obtain ⟨z,hz,_,_,hzE⟩ := replay_changes M bits true k w hw hk cap b hb hbI
    (by simpa only [sendCount,if_true,Nat.add_zero] using hb 50)
  refine ⟨z,hz,?_⟩
  have hbOut : Eval (setup M ≫ₛ LBank.align 1 0 ≫ₛ replay false M ≫ₛ publishHeader ≫ₛ replay true M)
      (initialStore 0 (scale M) bits) (graphWire M bits) (bank (.start bits) w z) := by
    have H := hvE.seq (hAlign.seq (haE.seq (hbE.seq hzE)))
    simpa only [graphWire,BookTape.tape,RowBridge.rows,List.length_map,← show rowCount R = (R.bind rawRecord).length from rfl,
      sendRows,if_true,if_false,rawRows,List.nil_append,List.append_assoc,RowBridge.refWidth_eq,B,k,n,R] using H
  exact init_eval 0 (scale M) bits _ hbOut

end Grid.Closed.Graph
