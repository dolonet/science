import Grid.RegLocalCircuitGate

/-! The circuit runner passes its computed section register into the
local emitter. Substituting it changes neither the signed sequence
nor the width of the stream. -/
namespace Grid.RegLocal.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.CookTableau Grid.Complexity.Stream

variable {q a r : ℕ}

theorem body_register {w S c degree n : ℕ} (a : Layout w)
    (he : a = exactLayout w S c degree n) (hS : 0 < S)
    (hU : controlBound S c degree n < 2^w) :
    a.sectionSize.value = bodySize S (band a.inputLength.value a.clock.value) a.clock.value := by
  let T := clock c degree n
  let B := band n T
  have H := computed_fields a he hS hU
  have hB : 0 < B := by simp [B,band]
  have hb : bodySize S B T < 2^w :=
    ((layout_words hS hB _ (by simp)).trans (control_gate_bound S c degree n)).trans_lt hU
  rw [H.1,H.2.1,he]
  exact Word.ofNat_value hb

def writeFromLayout {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (n w : ℕ)
    (regs : Layout w) (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (p : Bool) (out : σ) : Option σ :=
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have H := computed_fields regs hex hS hfit
  emitCircuit (T := regs.clock.value) put
    (Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode bits
      regs.inputLength.value regs.clock.value w)
    regs.sectionSize regs.gates.value
    (by rw [H.1,H.2.1]; exact H.2.2)
    (by rw [H.2.2]; exact (control_gate_bound ..).trans_lt hfit) p out

theorem writeFromLayout_value {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (n w : ℕ)
    (regs : Layout w) (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (p : Bool) (out : σ) :
    writeFromLayout put P bits n w regs hex hfit p out =
      Grid.CircuitRun.writeFromLayout put P bits n w regs hex hfit p out := by
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have H := computed_fields regs hex hS hfit
  have hm : regs.gates.value = gateCount (alphabetSize q a)
      (band regs.inputLength.value regs.clock.value) regs.clock.value := by
    rw [H.1,H.2.1]
    exact H.2.2
  have hc : regs.gates.value+4 < 2^w := by
    rw [H.2.2]
    exact (control_gate_bound ..).trans_lt hfit
  dsimp only [writeFromLayout,Grid.CircuitRun.writeFromLayout,Grid.CircuitRun.writeFromNumbers]
  exact emitCircuit_value (T := regs.clock.value) put
    (Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode bits
      regs.inputLength.value regs.clock.value w) regs.sectionSize (body_register regs hex hS hfit)
    regs.gates.value hm hc p out hS (by unfold band; omega)

def writeBinary {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) (out : σ) :
    Option σ :=
  let n := inputLength bits
  let S := alphabetSize q a
  let w := capacity S P.coefficient P.degree n
  have hS : 0 < S := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hfit := capacity_fits S P.coefficient P.degree n
  match he : layout w S P.coefficient P.degree n with
  | none => none
  | some regs => writeFromLayout put P bits n w regs
      (Option.some.inj (he.symm.trans (layout_correct w S P.coefficient P.degree n hS hfit))) hfit p out

set_option maxHeartbeats 750000 in
theorem writeBinary_value {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) (out : σ) :
    writeBinary put P bits p out = Grid.CircuitRun.writeBinary put P bits p out := by
  simp only [writeBinary,Grid.CircuitRun.writeBinary,writeFromLayout_value]
  rfl

theorem streams {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) (out : σ) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let w := capacity S P.coefficient P.degree n
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    writeBinary put P bits p out = some ((streamBits (m+3) w
      (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))).foldl put out) := by
  rw [writeBinary_value]
  exact Grid.CircuitRun.writeBinary_correct put P bits p out

end Grid.RegLocal.Circuit
