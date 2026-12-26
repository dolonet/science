import Grid.CircuitRunSource

/-! A binary-input, binary-output runner using the computed layout,
the bounded gate loop and the bit-valued signed stack. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

theorem computed_fields {w S c degree n : ℕ} (a : Layout w)
    (he : a = exactLayout w S c degree n) (hS : 0 < S)
    (hU : controlBound S c degree n < 2^w) :
    a.inputLength.value = n ∧ a.clock.value = clock c degree n ∧
      a.gates.value = gateCount S (band n (clock c degree n)) (clock c degree n) := by
  subst a
  have H := clock_registers S c degree n hS 0 (Nat.zero_le _)
  have hn := (H n (by simp)).trans_lt hU
  have ht := (H (clock c degree n) (by simp)).trans_lt hU
  have hm := (Nat.le_add_right (gateCount S (band n (clock c degree n)) (clock c degree n)) 4).trans_lt
    ((control_gate_bound S c degree n).trans_lt hU)
  exact ⟨Word.ofNat_value hn,Word.ofNat_value ht,Word.ofNat_value hm⟩

theorem capacity_signed (S c d n : ℕ) :
    signedWidth (gateCount S (band n (clock c d n)) (clock c d n)) ≤ capacity S c d n := by
  unfold signedWidth capacity
  simp only [binarySize_spec]
  exact (Nat.add_le_add_right (Nat.size_le_size (control_gate_bound S c d n)) 6).trans
    (wordWidth_logarithmic S c d n)

variable {q a r : ℕ}

def writeFromNumbers {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (w rn T m : ℕ)
    (hm : m = gateCount (alphabetSize q a) (band rn T) T) (hc : m+4 < 2^w)
    (p : Bool) (out : σ) : Option σ :=
  emitCircuit put (CircuitRun.Deterministic.wordBandModel P.deterministic P.encode bits rn T w) w m hm hc p out

private theorem writeFromNumbers_correct {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (w rn T m n : ℕ)
    (hm : m = gateCount (alphabetSize q a) (band rn T) T) (hc : m+4 < 2^w)
    (hn : rn = n) (ht : T = clock P.coefficient P.degree n)
    (hwidth : signedWidth (gateCount (alphabetSize q a) (band n (clock P.coefficient P.degree n))
      (clock P.coefficient P.degree n)) ≤ w) (p : Bool) (out : σ) :
    let T₀ := clock P.coefficient P.degree n
    let m₀ := gateCount (alphabetSize q a) (band n T₀) T₀
    let C := P.deterministic.rawBandModel P.encode bits n T₀
    writeFromNumbers put P bits w rn T m hm hc p out =
      some ((streamBits (m₀+3) w (recordsCircuit p (C.circuit T₀))).foldl put out) := by
  subst rn T m
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hB : 0 < band n (clock P.coefficient P.degree n) := by unfold band; omega
  have hb : band n (clock P.coefficient P.degree n) < 2^w :=
    (layout_words hS hB _ (by simp)).trans_lt hc
  rw [writeFromNumbers, CircuitRun.Deterministic.wordBandModel_spec _ _ _ _ _ _ hb]
  exact emitCircuit_correct put _ p out hS hB hc hwidth

def writeFromLayout {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (n w : ℕ)
    (regs : Layout w) (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (p : Bool) (out : σ) : Option σ :=
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have H := computed_fields regs hex hS hfit
  writeFromNumbers put P bits w regs.inputLength.value regs.clock.value regs.gates.value
    (by rw [H.1,H.2.1]; exact H.2.2)
    (by rw [H.2.2]; exact (control_gate_bound ..).trans_lt hfit) p out

theorem writeFromLayout_correct {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool)
    (n w : ℕ) (regs : Layout w)
    (hex : regs = exactLayout w (alphabetSize q a) P.coefficient P.degree n)
    (hfit : controlBound (alphabetSize q a) P.coefficient P.degree n < 2^w)
    (hwidth : signedWidth (gateCount (alphabetSize q a) (band n (clock P.coefficient P.degree n))
      (clock P.coefficient P.degree n)) ≤ w) (p : Bool) (out : σ) :
    let S := alphabetSize q a
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let C := P.deterministic.rawBandModel P.encode bits n T
    writeFromLayout put P bits n w regs hex hfit p out =
      some ((streamBits (m+3) w (recordsCircuit p (C.circuit T))).foldl put out) := by
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have H := computed_fields regs hex hS hfit
  exact writeFromNumbers_correct put P bits w _ _ _ n _ _ H.1 H.2.1 hwidth p out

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

theorem writeBinary_correct {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) (out : σ) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let w := capacity S P.coefficient P.degree n
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    writeBinary put P bits p out = some ((streamBits (m+3) w
      (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))).foldl put out) := by
  dsimp only [writeBinary]
  have hS : 0 < alphabetSize q a :=
    Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hfit := capacity_fits (alphabetSize q a) P.coefficient P.degree (inputLength bits)
  have hl := layout_correct _ _ _ _ _ hS hfit
  split
  · rename_i h
    rw [hl] at h
    contradiction
  · rename_i regs he
    have hex := Option.some.inj (he.symm.trans hl)
    have h := writeFromLayout_correct put P bits (inputLength bits) _ regs hex hfit
      (capacity_signed ..) p out
    rw [h]
    have hn : inputLength bits = (bits.map P.encode).length := by simp
    rw [hn, P.deterministic.rawBandModel_spec]
    rfl

def produce {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    Option (List Bool) :=
  (writeBinary (fun s b => b :: s) P bits p []).map List.reverse

private theorem reverse_sink (l acc : List Bool) :
    (l.foldl (fun s v => v :: s) acc).reverse = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih,List.reverse_cons,List.append_assoc]

theorem produce_correct {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let w := capacity S P.coefficient P.degree n
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    produce P bits p = some (streamBits (m+3) w
      (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))) := by
  dsimp only [produce]
  rw [writeBinary_correct]
  change some ((_ : List Bool).reverse) = _
  rw [reverse_sink, List.reverse_nil, List.nil_append]

theorem produce_decode {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    (produce P bits p).bind decodeStream =
      some (m+3, tape (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))) := by
  dsimp only
  rw [produce_correct, Option.some_bind]
  apply decodeStream_spec
  · apply lt_of_le_of_lt (Nat.le_succ _)
    exact (control_gate_bound ..).trans_lt (capacity_fits ..)
  · intro r hr b hb e he
    have H := (emitted_record_budget P.deterministic (bits.map P.encode)
      (clock P.coefficient P.degree (bits.map P.encode).length) p).2.2.2 r hr b hb e he
    exact ⟨H.1,H.2.trans_le (Nat.pow_le_pow_right (by decide)
      (capacity_signed (alphabetSize q a) P.coefficient P.degree (bits.map P.encode).length))⟩

end Grid.CircuitRun
