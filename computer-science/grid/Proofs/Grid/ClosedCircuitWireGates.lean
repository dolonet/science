import Grid.ClosedCircuitOutputFinite
import Grid.ClosedCircuitGateEmit

/-! The capacity and register invariant shared by the counting and
printing passes. The local gate evaluator uses the same fixed code in
each pass and only receives the addresses and flags present on tape. -/
namespace Grid.Closed.Circuit
open Register TimeCircuit Complexity.CookTableau Complexity.Stream
open Graph (rowCount sendCount sendRows)

abbrev sourceGateCount {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) :=
  gateCount (alphabetSize q a)
    (band (bits.map P.encode).length (time P.coefficient P.degree bits.length))
    (time P.coefficient P.degree bits.length)

abbrev localRecord {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool)
    (i : Fin (sourceGateCount P bits)) : Record :=
  P.deterministic.gateRecordAt (bits.map P.encode) (time P.coefficient P.degree bits.length) polarity i

theorem wire_ranges {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) :
    let w := physicalWidth P bits.length
    let m := sourceGateCount P bits
    let k := RowBridge.refWidth (outputBound (sourceCircuit P bits) polarity)
    0 < w ∧ k ≤ w ∧ m+3 < 2^w ∧ 4 ≤ 2^w := by
  let w := physicalWidth P bits.length
  let m := sourceGateCount P bits
  let k := RowBridge.refWidth (outputBound (sourceCircuit P bits) polarity)
  have hw : 0 < w := Nat.mul_pos (by unfold scale; omega) (Nat.size_pos.mpr (by omega))
  have hs : m+3+rowCount (recordsCircuit polarity (sourceCircuit P bits))+5 < 2^w := by
    simpa only [m,sourceGateCount,List.length_map,Graph.rowCount,sourceCircuit] using header_fits P bits polarity
  have hk : k ≤ w := by
    change CircuitRun.binarySize (outputBound (sourceCircuit P bits) polarity+2) ≤ w
    rw [CircuitRun.binarySize_spec]
    exact Nat.size_le.mpr (by simpa only [outputBound,RowBridge.printedBound,Nat.add_assoc] using hs)
  change 0 < w ∧ k ≤ w ∧ m+3 < 2^w ∧ 4 ≤ 2^w
  exact ⟨hw,hk,by omega,by omega⟩

/-- Single-address execution at the frame width of a fixed input. -/
def LocalGateExecution {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool) : Prop :=
  let w := physicalWidth P bits.length
  ∀ (emit : Bool) (k : ℕ) (v : Values 96) (i : Fin (sourceGateCount P bits)),
    Fits v w → sourceInvariant P bits v → v 17 = i.val → v 40 < 2 → v 92 < 2 →
    (emit = true → k ≤ w ∧ sourceGateCount P bits+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1) →
    v 50+sendCount emit [localRecord P bits polarity i] < 2^w →
    ∃ z, Fits z w ∧ keepGate v z ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 50 = v 50+sendCount emit [localRecord P bits polarity i] ∧
      Changes (atGate P.deterministic P.encode emit polarity) (.start bits) w v
        (sendRows emit k (sourceGateCount P bits+3) [localRecord P bits polarity i]) z

theorem wire_gate_cases_of_local {q a r : ℕ} {L : List Bool → Prop}
    (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (bits : List Bool) (polarity : Bool)
    (hLocal : LocalGateExecution P bits polarity) : WireGateCases P bits polarity := by
  obtain ⟨_,hk,hm,h4⟩ := wire_ranges P bits polarity
  have make (emit : Bool) (k : ℕ) (hk' : k ≤ physicalWidth P bits.length) :
      GateAction bits (sourceCircuit P bits) polarity emit k (physicalWidth P bits.length)
        (sourceInvariant P bits) (atGate P.deterministic P.encode emit polarity) := by
    intro v hv hReady h20 i h17 hcount
    obtain ⟨⟨hI,hMark,h40,h92⟩,h23⟩ := hReady
    obtain ⟨z,hz,hK,hz40,hz92,hz50,hzE⟩ := hLocal emit k v i hv hI h17 h40 h92
      (fun he => ⟨hk',hm.le,h4,hMark he⟩) hcount
    have kz (j) (hj : j ∈ fixedSlots) : z j = v j :=
      hK j (List.mem_append.mpr (Or.inl hj))
    have inv := (source_layout P bits).fixed v z hI kz
    exact ⟨z,hz,⟨⟨inv,fun e => (hK 56 (by decide)).trans (hMark e),hz40,hz92⟩,
      (hK 23 (by decide)).symm ▸ h23⟩,hK 17 (by decide),(hK 20 (by decide)).symm ▸ h20,hz50,hzE⟩
  exact ⟨make false 0 (Nat.zero_le _),make true _ hk⟩

end Grid.Closed.Circuit
