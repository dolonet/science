import Grid.ClosedCircuitOutputBank
import Grid.ClosedCircuitLayoutBoot

/-! Combine the physical circuit layout with the two replay passes
and reduce exact finite-machine output to the pointwise gate theorem. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Stream
open Graph (Slot Program shortWord paddedBank rowCount)

def sourceCircuit {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) :=
  P.deterministic.realizingCircuit (bits.map P.encode) (time P.coefficient P.degree bits.length)

def wireOutput {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) :=
  outputTape (sourceCircuit P bits) polarity

def wireCode {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (polarity : Bool) : Graph.Program :=
  withFrame 0 (scale P) (setup (alphabetSize q a) P.coefficient P.degree ≫ₛ LBank.align 1 0 ≫ₛ
    writeFromBank (atGate P.deterministic P.encode false polarity) (atGate P.deterministic P.encode true polarity) polarity)

abbrev sourceInvariant {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) :=
  Registers (alphabetSize q a) P.coefficient P.degree bits.length

private theorem fixed_registers {S c d n : ℕ} {v z : Values 96} (h : Registers S c d n v)
    (keep : Fixed v z) : Registers S c d n z := by
  obtain ⟨hl,ht,hb,hs,hS,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h24⟩ := h
  constructor <;> first
    | exact (keep _ (by decide)).trans (by assumption)
    | exact (keep 9 (by decide)).trans (h9.trans (congrArg (·+2) (keep 8 (by decide)).symm))

private theorem last_out (S B T : ℕ) :
    (outId (S:=S) (B:=B) (T:=T) (Fin.last (B*S))).val = gateCount S B T-1 := by
  change 2+(bodySize S B T+B*S) = gateCount S B T-1
  unfold gateCount
  have H := Nat.zero_le (B*S)
  omega

theorem source_layout {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) :
    ReplayLayout (sourceInvariant P bits)
      (gateCount (alphabetSize q a) (band (bits.map P.encode).length (time P.coefficient P.degree bits.length))
        (time P.coefficient P.degree bits.length)) (sourceCircuit P bits).out.val := by
  let S := alphabetSize q a
  let c := P.coefficient
  let d := P.degree
  let n := bits.length
  have H : gateCount S (band (bits.map P.encode).length (time c d n)) (time c d n) = totalGates S c d n := by
    simp only [List.length_map]
  refine ⟨fun _ _ h k => fixed_registers h k,?_,?_,?_,?_,fun _ h => h.zero⟩
  · intro v h
    rw [H]
    exact h.cellCount
  · intro v h
    rw [H]
    exact h.guards
  · intro v h
    rw [H]
    exact h.gates
  · intro v h
    change v 13 = (outId (Fin.last (_*S))).val
    rw [last_out,H]
    exact h.final

private theorem align_source (bits : List Bool) (w : ℕ) (v : Values 96) (hw : (bits.length+2).size ≤ w) :
    Eval (LBank.align 1 0) (paddedBank bits w v) []
      (bank (.start bits) w (Function.update v 0 0)) := by
  have hl : (shortWord bits).length ≤ (digits w (v 1)).length := by
    simpa only [digits_length,show (shortWord bits).length = (bits.length+2).size from (bootstrap_digits bits).2] using hw
  have h := LBank.align_eval (bank (.start bits) w v) (i:=1) (j:=0) (by decide) (digits w (v 1)) (shortWord bits) hl
  have hz : List.replicate (digits w (v 1)).length false = digits w 0 := by
    rw [digits_length]
    exact digits_of_value (List.length_replicate w false) (little_zeros w)
  rwa [hz,setWord_eq (bank_AtWord (.start bits) w v 1),bank_set] at h

def WireGateCases {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) : Prop :=
  let w := physicalWidth P bits.length
  let C := sourceCircuit P bits
  GateAction bits C polarity false 0 w (sourceInvariant P bits) (atGate P.deterministic P.encode false polarity) ∧
    GateAction bits C polarity true (RowBridge.refWidth (outputBound C polarity)) w
      (sourceInvariant P bits) (atGate P.deterministic P.encode true polarity)

theorem wire_eval_from_gate_cases {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool)
    (hGate : WireGateCases P bits polarity) :
    ∃ z, Fits z (physicalWidth P bits.length) ∧
      Eval (wireCode P polarity) (Store.start 96 bits) (wireOutput P bits polarity)
        (bank (.start bits) (physicalWidth P bits.length) z) := by
  let w := physicalWidth P bits.length
  let C := sourceCircuit P bits
  have hws : (bits.length+2).size ≤ w := Nat.le_mul_of_pos_left _ (by unfold scale; omega)
  have hw : 0 < w := (Nat.size_pos.mpr (by omega : 0 < bits.length+2)).trans_le hws
  obtain ⟨v,hv,hvR,hvK,hvE⟩ := setup_eval P bits
  let u := Function.update v 0 0
  have hu := updates_fit hv 0 0 (Nat.two_pow_pos w)
  have hKeep : Fixed v u := by
    intro j hj
    have H : ∀ j : Slot, j ∈ fixedSlots → j ≠ 0 := by decide
    simp [u,H j hj]
  have huR := fixed_registers hvR hKeep
  have hu0 : InitialCounters u := by simpa [InitialCounters,u] using hvK
  obtain ⟨h23,h20,h50,_,h40,h92⟩ := hu0
  have huI : Ready (sourceInvariant P bits) false 0 u := by
    exact ⟨⟨⟨huR,fun e => Bool.noConfusion e,by simp [h40],by simp [h92]⟩,by simp [h20]⟩,by simp [h23]⟩
  have hHeader := header_fits P bits polarity
  have hSize : gateCount (alphabetSize q a) (band (bits.map P.encode).length
      (time P.coefficient P.degree bits.length)) (time P.coefficient P.degree bits.length)+3+
      rowCount (recordsCircuit polarity C)+5 < 2^w := by
    simpa only [List.length_map,Graph.rowCount,C,sourceCircuit] using hHeader
  obtain ⟨z,hz,hzE⟩ := write_bank_changes C (source_layout P bits) bits polarity w hw _ _
    hSize hGate.1 hGate.2 u hu huI h50
  refine ⟨z,hz,?_⟩
  exact init_eval 0 (scale P) bits _ (hvE.seq ((align_source bits w v hws).seq hzE))

theorem wireOutput_spec {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) :
    RegLocal.circuitBook P bits polarity = some (wireOutput P bits polarity) := by
  rw [RegLocal.circuitBook_value]
  let F (n : ℕ) := outputTape
    (P.deterministic.realizingCircuit (bits.map P.encode) (clock P.coefficient P.degree n)) polarity
  have H : RowBridge.circuitBook P bits polarity = some (F (bits.map P.encode).length) := by
    dsimp only [F]
    rw [outputTape_eq]
    exact RowBridge.circuitBook_spec P bits polarity
  exact H.trans (congrArg (fun n => some (F n)) (List.length_map _ _))

end Grid.Closed.Circuit
