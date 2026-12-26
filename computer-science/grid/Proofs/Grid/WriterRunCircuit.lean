import Grid.WriterRunLoops

/-! Replay gates directly from their decoded address and the resident
section register. The two polarities use the same local gate computation. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.CookTableau Grid.Complexity.Guard
open Grid.Complexity.Stream

variable {q a r : ℕ}

def next {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (j : Fin m) : Option Record := do
  let i := Fin.cast hm j
  let addr ← RegLocal.Circuit.sectionAddress body i
  let g ← RegLocal.Circuit.gate C body addr
  some (gateRecord p i g)

def replay {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (hcap : m+4 < 2^w) : Replay :=
  fun _ use s => do
    let s ← use s (.start,load m 0 0 0 0 0)
    let s ← over (fun s j => use s (guardRecord m j)) (show m+2 < 2^w by omega) s
    let final ← RegLocal.Circuit.finalReference (S := S) (B := B) (T := T) body (Fin.last (B*S))
    let s ← use s (finishRecord p final)
    over (fun s j => (next C body p hm j).bind (use s)) (show m < 2^w by omega) s

theorem replays {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (hcap : m+4 < 2^w)
    (hb : body.value = bodySize S B T) (hS : 0 < S) (hB : 0 < B) :
    Replays (replay C body p hm hcap) (recordsCircuit p (C.circuit T)) := by
  subst m
  intro σ use s
  have hfinal : outId (S := S) (B := B) (T := T) (Fin.last (B*S)) = (C.circuit T).out := rfl
  simp only [replay, over_spec, next, Fin.cast_refl, id_eq,
    RegLocal.Circuit.sectionAddress_exact _ hb _ hS hB hcap,
    RegLocal.Circuit.gate_exact _ _ hb _ hS hB hcap,
    RegLocal.Circuit.finalReference_exact _ hb _ hcap, hfinal, Bind.bind, Option.some_bind]
  simp only [recordsCircuit, Grid.Complexity.Stream.preamble, Nat.add_zero, fold_append, List.foldlM_cons]
  rw [← List.map_coe_finRange]
  simp only [List.map_map, fold_map, Function.comp_apply, Bind.bind, finishRecord, guardRecord, Option.bind_assoc]
  rfl

def runFromLayout {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (x : List Bool) (n w : ℕ)
    (regs : Layout w) (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w) (p : Bool) (out : σ) :
    Option σ :=
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have H := computed_fields regs hex hS hfit
  let C := Deterministic.wordBandModel P.deterministic P.encode x
    regs.inputLength.value regs.clock.value w
  have hm : regs.gates.value = gateCount (alphabetSize q a)
      (band regs.inputLength.value regs.clock.value) regs.clock.value := by
    rw [H.1,H.2.1]; exact H.2.2
  have hcap : regs.gates.value+4 < 2^w := by rw [H.2.2]; exact (control_gate_bound ..).trans_lt hfit
  let rs := replay C regs.sectionSize p hm hcap
  WriterRun.writeBook rs (regs.gates.value+3) put out

def run {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (x : List Bool) (p : Bool) (out : σ) :
    Option σ :=
  let n := inputLength x
  let S := alphabetSize q a
  let w := capacity S P.coefficient P.degree n
  have hS : 0 < S := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hfit := capacity_fits S P.coefficient P.degree n
  match he : layout w S P.coefficient P.degree n with
  | none => none
  | some regs => runFromLayout put P x n w regs
      (Option.some.inj (he.symm.trans (layout_correct w S P.coefficient P.degree n hS hfit))) hfit p out

theorem runFromLayout_spec {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (x : List Bool) (n w : ℕ)
    (regs : Layout w) (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w) (p : Bool) (out : σ) :
    let S := alphabetSize q a
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let C := P.deterministic.rawBandModel P.encode x n T
    let rows := RowBridge.rows (m+3) (recordsCircuit p (C.circuit T))
    let B := RowBridge.printedBound (m+3) rows.length
    runFromLayout put P x n w regs hex hfit p out =
      some ((BookTape.tape B (m+3) (RowBridge.points (m+3)) rows).foldl put out) := by
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  let B := band regs.inputLength.value regs.clock.value
  have hB : 0 < B := by
    change 0 < band regs.inputLength.value regs.clock.value
    unfold band
    omega
  have hf := computed_fields regs hex hS hfit
  have hm : regs.gates.value = gateCount (alphabetSize q a) B regs.clock.value := by
    change regs.gates.value = gateCount (alphabetSize q a)
      (band regs.inputLength.value regs.clock.value) regs.clock.value
    rw [hf.1, hf.2.1]; exact hf.2.2
  have hcap : regs.gates.value+4 < 2^w := by rw [hf.2.2]; exact (control_gate_bound ..).trans_lt hfit
  have H := replays (Deterministic.wordBandModel P.deterministic P.encode x
    regs.inputLength.value regs.clock.value w) regs.sectionSize p hm hcap
    (RegLocal.Circuit.body_register regs hex hS hfit) hS hB
  have hBW : B < 2^w := ((layout_words hS hB _ (by simp)).trans_lt (by rwa [← hm]))
  unfold runFromLayout
  dsimp only
  rw [WriterRun.writeBook_spec _ _ _ H, Deterministic.wordBandModel_spec _ _ _ _ _ _ hBW,
    hf.1, hf.2.1, hf.2.2]

set_option maxHeartbeats 600000 in
theorem run_value {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (x : List Bool) (p : Bool) (out : σ) :
    run put P x p out = RowBridge.writeBook (RegLocal.circuitSource P x p) put out := by
  dsimp only [run, RegLocal.circuitSource]
  let S := alphabetSize q a
  let n := inputLength x
  let w := capacity S P.coefficient P.degree n
  have hS : 0 < S := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hfit := capacity_fits S P.coefficient P.degree n
  have hl := layout_correct w S P.coefficient P.degree n hS hfit
  split
  · rename_i h
    rw [hl] at h
    contradiction
  · rename_i regs he
    have H := RowBridge.writeBook_spec (RegLocal.circuitSource P x p)
      (fun σ put out => RegLocal.Circuit.streams put P x p out)
      ((Nat.le_succ _).trans_lt ((control_gate_bound ..).trans_lt (capacity_fits ..)))
      (Grid.RowTransfer.circuit_refs p (P.deterministic.realizingCircuit (x.map P.encode)
        (clock P.coefficient P.degree (x.map P.encode).length))) put out
    rw [runFromLayout_spec, H]
    have hn : inputLength x = (x.map P.encode).length := by simp
    rw [hn, P.deterministic.rawBandModel_spec]
    rfl

def book {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) : Option (List Bool) :=
  (run (fun acc b => b :: acc) P x p []).map List.reverse

theorem book_value {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) : book P x p = RegLocal.circuitBook P x p := by
  rw [book, run_value]
  rfl

end Grid.WriterRun.Circuit
