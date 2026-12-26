import Grid.WriterRunBoot
import Grid.WriterRunCircuitDriver
import Grid.WriterRunCircuitInput

/-! From input-length scan to the actual BookTape bits for either circuit
polarity, using the same two-pass controller as the graph writer. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.CookTableau Grid.Complexity.Guard
open Grid.Complexity.Stream Program
variable {q a r : ℕ}

def actualReplay {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) {w : ℕ} (u : Layout w) (p : Bool)
    (hm : u.gates.value = gateCount (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value)
    (hc : u.gates.value+4 < 2^w) : Book.Replay (RowBridge.adapterWidth w) :=
  let W := RowBridge.adapterWidth w
  let C := Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode x u.inputLength.value u.clock.value w
  let init := initialProgram P.deterministic P.encode x u.inputLength.value u.clock.value w
  let finish := (finalProgram (S:=alphabetSize q a) (B:=band u.inputLength.value u.clock.value)
    (T:=u.clock.value) u.sectionSize (Fin.last (band u.inputLength.value u.clock.value*alphabetSize q a))).thenDo
    (fun z => .done (z.map (Fin.cast hm.symm)))
  replayProgram p (hc.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [W,RowBridge.adapterWidth]; omega)))
    (u.words.map (RegLocal.word W ∘ Word.value)) (retag W finish)
    (fun j => retag W (nextProgram C u.sectionSize p hm init j))

theorem actualReplay_value {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) {w : ℕ} (u : Layout w) (p : Bool)
    (hm : u.gates.value = gateCount (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value)
    (hc : u.gates.value+4 < 2^w)
    (hb : u.sectionSize.value = bodySize (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value) :
    Book.Replays (actualReplay P x u p hm hc)
      (recordsCircuit p ((Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode x u.inputLength.value u.clock.value w).circuit u.clock.value)) := by
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < band u.inputLength.value u.clock.value := by unfold band; omega
  have hcap : gateCount (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value+4 < 2^w := by rwa [← hm]
  have hW : u.gates.value+4 < 2^RowBridge.adapterWidth w := hc.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold RowBridge.adapterWidth; omega))
  refine replayProgram_value _ _ _ hm hc hW _ _ _ ?_ ?_ hb hS hB
  · rw [retag_value,value_then,finalProgram_value]
    rfl
  · intro j
    rw [retag_value,nextProgram_value _ _ _ _ _ _ (fun p => initialProgram_value _ _ _ _ _ _ p) hb hS hB hcap]

theorem actualReplay_within {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) {w : ℕ} (u : Layout w) (p : Bool)
    (hm : u.gates.value = gateCount (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value)
    (hc : u.gates.value+4 < 2^w) : Book.Fits (actualReplay P x u p hm hc) 51 := by
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < band u.inputLength.value u.clock.value := by unfold band; omega
  have hW : u.gates.value+4 < 2^RowBridge.adapterWidth w := hc.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold RowBridge.adapterWidth; omega))
  refine replayProgram_within p hW _ _ _ 19 ?_ ?_ ?_
  · simp [Layout.words]
  · apply widen (retag_within (then_within (finalProgram_within _ _) ?_))
    · unfold RowBridge.adapterWidth
      omega
    · exact widen (done_within _) (Nat.zero_le _)
  · intro j
    apply widen (retag_within (nextProgram_within _ _ _ _ _ _ (fun p => initialProgram_within _ _ _ _ _ _ p) hS hB))
    unfold RowBridge.adapterWidth
    omega

def runLayout {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (n w : ℕ) (u : Layout w)
    (he : u = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hf : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (p : Bool) (put : Put σ) (s : σ) : Program (RowBridge.adapterWidth w) (Option σ) :=
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have h := computed_fields u he hS hf
  have hm : u.gates.value = gateCount (alphabetSize q a) (band u.inputLength.value u.clock.value) u.clock.value := by
    rw [h.1,h.2.1,h.2.2]
  have hc : u.gates.value+4 < 2^w := by rw [h.2.2]; exact (control_gate_bound ..).trans_lt hf
  Book.run (actualReplay P x u p hm hc) (RegLocal.word _ (u.gates.value+3)) put s

private theorem circuit_count {S B T w : ℕ} (C : LocalModel S B) (p : Bool) (h : gateCount S B T+4 < 2^w) :
    (recordsCircuit p (C.circuit T)).length ≤ 2^(w+2) := by
  simp only [recordsCircuit,preamble,List.length_append,List.length_cons,List.length_map,List.length_range,
    List.length_finRange,zero_add,Nat.add_zero]
  rw [pow_add]
  change _ ≤ 2^w*4
  omega

private theorem runLayout_value {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (n w : ℕ) (u : Layout w)
    (he : u = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hf : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (hw : signedWidth u.gates.value ≤ w) (p : Bool) (put : Put σ) (s : σ) :
    (runLayout P x n w u he hf p put s).value = runFromLayout put P x n w u he hf p s := by
  let W := RowBridge.adapterWidth w
  let C := Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode x u.inputLength.value u.clock.value w
  let B := band u.inputLength.value u.clock.value
  let rs := recordsCircuit p (C.circuit u.clock.value)
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < B := by dsimp only [B,band]; omega
  have h := computed_fields u he hS hf
  have hm : u.gates.value = gateCount (alphabetSize q a) B u.clock.value := by dsimp [B]; rw [h.1,h.2.1,h.2.2]
  have hc : u.gates.value+4 < 2^w := by rw [h.2.2]; exact (control_gate_bound ..).trans_lt hf
  have hc' : gateCount (alphabetSize q a) B u.clock.value+4 < 2^w := by rwa [← hm]
  have hww : w ≤ W := by dsimp only [W,RowBridge.adapterWidth]; omega
  have H := Nat.pow_le_pow_right (by decide : 0 < 2) hww
  have hn : (RegLocal.word W (u.gates.value+3)).value = u.gates.value+3 := RegLocal.word_value (by omega)
  have hr := actualReplay_value P x u p hm hc (RegLocal.Circuit.body_register u he hS hf)
  have hcap := adapterCapacity (u.gates.value+3) w rs (by omega) (circuit_count C p hc')
  have hfile (r : Record) (hm : r ∈ rs) (i : Reg) : r.2 i < 2^W :=
    ((circuit_space p (C.circuit u.clock.value)).1 r hm i).trans_lt (hc'.trans_le H)
  have hstack (r : Record) (hi : r ∈ rs) : fitsStack W r := by
    intro b hb e e'
    have he := (circuit_space p (C.circuit u.clock.value)).2.2.2 r hi b hb e e'
    exact ⟨he.1,he.2.trans_le (Nat.pow_le_pow_right (by decide) ((hm ▸ hw).trans hww))⟩
  dsimp only [runLayout,runFromLayout]
  rw [Book.run_value _ _ _ _ rs hr (by rwa [hn]) hfile hstack, hn]
  have hr' : Replays (fun σ next u' => (actualReplay P x u p hm hc σ (fun _ => [])
      (fun s r => .done (next s r)) u').value) rs :=
    fun σ next s => hr σ (fun _ => []) (fun s r => .done (next s r)) s
  rw [WriterRun.writeBook_spec _ _ _ hr', WriterRun.writeBook_spec _ _ _
    (replays C u.sectionSize p hm hc (RegLocal.Circuit.body_register u he hS hf) hS hB)]

private theorem runLayout_within {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (n w : ℕ) (u : Layout w)
    (he : u = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hf : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (p : Bool) (put : Put σ) (s : σ) :
    Within (runLayout P x n w u he hf p put s) (105*RowBridge.adapterWidth w+54) := by
  let C := Grid.CircuitRun.Deterministic.wordBandModel P.deterministic P.encode x u.inputLength.value u.clock.value w
  let B := band u.inputLength.value u.clock.value
  let rs := recordsCircuit p (C.circuit u.clock.value)
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have h := computed_fields u he hS hf
  have hm : u.gates.value = gateCount (alphabetSize q a) B u.clock.value := by dsimp [B]; rw [h.1,h.2.1,h.2.2]
  have hc : u.gates.value+4 < 2^w := by rw [h.2.2]; exact (control_gate_bound ..).trans_lt hf
  have hc' : gateCount (alphabetSize q a) B u.clock.value+4 < 2^w := by rwa [← hm]
  have hn : (RegLocal.word (RowBridge.adapterWidth w) (u.gates.value+3)).value = u.gates.value+3 :=
    RegLocal.word_value ((by omega : u.gates.value+3 < 2^w).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold RowBridge.adapterWidth; omega)))
  apply Book.run_within _ _ _ _ rs (actualReplay_value P x u p hm hc (RegLocal.Circuit.body_register u he hS hf))
    51 (actualReplay_within P x u p hm hc)
  rw [hn]
  exact adapterCapacity _ _ _ (by omega) (circuit_count C p hc')

private theorem capLayout {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L) (n : ℕ) :
    let S := alphabetSize q a
    let w := capacity S P.coefficient P.degree n
    (layoutProgram w S P.coefficient P.degree n).value = some (exactLayout w S P.coefficient P.degree n) := by
  have hS : 0 < alphabetSize q a := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  dsimp only
  rw [layoutProgram_value]
  exact layout_correct _ _ _ _ _ hS (capacity_fits ..)

private def present {α : Type} {a : α} : {o : Option α // o = some a} → {x : α // x = a}
  | ⟨some x,h⟩ => ⟨x,Option.some.inj h⟩
  | ⟨none,h⟩ => nomatch h

def fromLength {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) (put : Put σ) (s : σ) (n : {n : ℕ // n = x.length}) : Program 0 (Option σ) :=
  let S := alphabetSize q a
  let w := capacity S P.coefficient P.degree n.val
  let fields := attach (layoutProgram w S P.coefficient P.degree n.val)
    (fun u => u = some (exactLayout w S P.coefficient P.degree n.val)) (capLayout P n.val)
  retag 0 (fields.thenDo (fun z =>
    let u := present z
    retag w (runLayout P x n.val w u.val u.property (capacity_fits ..) p put s)))

def execute {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) (put : Put σ) (s : σ) : Program 0 (Option σ) :=
  (readLength x).thenDo (fromLength P x p put s)

set_option maxHeartbeats 600000 in
theorem execute_value {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) (put : Put σ) (s : σ) :
    (execute P x p put s).value = RowBridge.writeBook (RegLocal.circuitSource P x p) put s := by
  simp only [execute,value_then]
  generalize (readLength x).value = n
  obtain ⟨n,hn⟩ := n
  subst n
  simp only [fromLength,retag_value,value_then,Subtype.coe_mk]
  let S := alphabetSize q a
  let w := capacity S P.coefficient P.degree x.length
  let u := exactLayout w S P.coefficient P.degree x.length
  generalize (attach (layoutProgram w S P.coefficient P.degree x.length)
    (fun s => s = some u) (capLayout P x.length)).value = z
  have hS : 0 < S := Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hf := capacity_fits S P.coefficient P.degree x.length
  have hw : signedWidth (present z).val.gates.value ≤ w := by
    rw [(computed_fields (present z).val (present z).property hS hf).2.2]
    exact capacity_signed ..
  rw [runLayout_value _ _ _ _ _ _ _ hw,runFromLayout_spec]
  have H := RowBridge.writeBook_spec (RegLocal.circuitSource P x p)
    (fun σ put out => RegLocal.Circuit.streams put P x p out)
    ((Nat.le_succ _).trans_lt ((control_gate_bound ..).trans_lt (capacity_fits ..)))
    (Grid.RowTransfer.circuit_refs p (P.deterministic.realizingCircuit (x.map P.encode)
      (clock P.coefficient P.degree (x.map P.encode).length))) put s
  rw [H]
  have hn : x.length = (x.map P.encode).length := by simp
  rw [hn,P.deterministic.rawBandModel_spec]
  rfl

theorem execute_within {σ : Type} {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) (put : Put σ) (s : σ) :
    let w := capacity (alphabetSize q a) P.coefficient P.degree x.length
    Within (execute P x p put s) (105*RowBridge.adapterWidth w+54+2*x.length.size+1) := by
  dsimp only
  apply then_within
  · exact widen (readLength_within x) (by omega)
  · generalize (readLength x).value = n
    obtain ⟨n,hn⟩ := n
    subst n
    dsimp only [fromLength,Subtype.coe_mk]
    apply retag_within
    apply then_within
    · apply widen (attach_within _ _ _ (layoutProgram_within _ _ _ _ _))
      unfold RowBridge.adapterWidth
      omega
    · exact widen (retag_within (runLayout_within _ _ _ _ _ _ _ _ _ _)) (by omega)

def bits {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) : Option (List Bool) :=
  ((execute P x p (fun acc b => b::acc) []).value).map List.reverse

theorem bits_value {L : List Bool → Prop} (P : PolynomialDecider (q := q) (a := a) (r := r) L)
    (x : List Bool) (p : Bool) : bits P x p = RegLocal.circuitBook P x p := by
  rw [bits,execute_value]
  rfl

end Grid.WriterRun.Circuit
