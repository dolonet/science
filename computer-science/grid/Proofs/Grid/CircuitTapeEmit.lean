import Grid.CircuitTapeInput
import Grid.CircuitTapeDecode
import Grid.CircuitTapeAddress

/-! The writer enumerates records with an increasing counter and sends every
literal directly to a bit sink. It does not enumerate the circuit's values. -/
namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def signedWidth (m : ℕ) := (m+4).size + 6

def putLocalCircuit {σ : Type} {S B : ℕ} (put : Put σ) (C : LocalModel S B)
    (T : ℕ) (b : Bool) (out : σ) : σ :=
  let m := gateCount S B T
  let w := signedWidth m
  let s := putHeader put (m+3) w out
  let s := putRecord put w (.start, load m 0 0 0 0 0) s
  let s := forGates (m := m+2) (fun s j => putRecord put w (.guard, load m 0 j.val 0 0 0) s) s
  let s := putRecord put w (.finish (!b), load m 0 0 (C.circuit T).out.val 0 0) s
  forGates (m := m) (fun s j =>
    putRecord put w (gateRecord b j (nodeGate C (splitAddress j))) s) s

private theorem fold_records {σ : Type} (put : Put σ) (w : ℕ) (l : List Record) (s : σ) :
    l.foldl (fun s r => putRecord put w r s) s = (l.bind (recordBits w)).foldl put s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.cons_bind, List.foldl_append, ← putRecord_spec, ih]

theorem putLocalCircuit_spec {σ : Type} {S B : ℕ} (put : Put σ) (C : LocalModel S B)
    (T : ℕ) (b : Bool) (out : σ) :
    let m := gateCount S B T
    putLocalCircuit put C T b out =
      (streamBits (m+3) (signedWidth m) (recordsCircuit b (C.circuit T))).foldl put out := by
  dsimp only [putLocalCircuit, recordsCircuit, preamble, streamBits]
  simp only [forGates_spec, List.append_bind, List.foldl_append, List.cons_bind, putHeader_spec]
  rw [← List.map_coe_finRange]
  simp only [List.map_map, List.foldl_map, Function.comp_apply, LocalModel.circuit, Function.comp_def, splitAddress_spec,
    putRecord_spec]
  rw [← fold_records, ← fold_records]
  simp only [List.foldl_map, Function.comp_def, putRecord_spec]

open Grid.CircuitTape

def powLoop (base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j+1, acc => powLoop base j (addRepeated acc base 0)

theorem powLoop_spec (base j acc : ℕ) : powLoop base j acc = acc * base^j := by
  induction j generalizing acc with
  | zero => simp [powLoop]
  | succ j ih =>
    rw [powLoop, ih, addRepeated_spec, zero_add, pow_succ]
    ac_rfl

def clockOnTape (c d n : ℕ) := addRepeated c (powLoop (n+1) d 1) 0

theorem clockOnTape_spec (c d n : ℕ) : clockOnTape c d n = clock c d n := by
  simp [clockOnTape, clock, powLoop_spec, addRepeated_spec]

variable {q a r : ℕ}

def putBinaryCircuit {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) (out : σ) : σ :=
  let n := countBits bits 0
  let T := clockOnTape P.coefficient P.degree n
  putLocalCircuit put (P.deterministic.rawBandModel P.encode bits n T) T b out

theorem putBinaryCircuit_spec {σ : Type} {L : List Bool → Prop} (put : Put σ)
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) (out : σ) :
    let y := bits.map P.encode
    let T := clock P.coefficient P.degree y.length
    let m := gateCount (alphabetSize q a) (band y.length T) T
    putBinaryCircuit put P bits b out =
      (streamBits (m+3) (signedWidth m) (recordsCircuit b (P.deterministic.realizingCircuit y T))).foldl put out := by
  dsimp only [putBinaryCircuit, Deterministic.realizingCircuit]
  rw [countBits_spec, zero_add, clockOnTape_spec, ← List.length_map (f := P.encode), P.deterministic.rawBandModel_spec]
  exact putLocalCircuit_spec ..

def binaryCircuitBits {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) : List Bool :=
  (putBinaryCircuit (fun s v => v :: s) P bits b []).reverse

private theorem foldl_cons_reverse (l acc : List Bool) :
    (l.foldl (fun s v => v :: s) acc).reverse = acc.reverse ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, List.reverse_cons, List.append_assoc]

theorem binaryCircuitBits_spec {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) :
    let y := bits.map P.encode
    let T := clock P.coefficient P.degree y.length
    let m := gateCount (alphabetSize q a) (band y.length T) T
    binaryCircuitBits P bits b =
      streamBits (m+3) (signedWidth m) (recordsCircuit b (P.deterministic.realizingCircuit y T)) := by
  dsimp only [binaryCircuitBits]
  rw [putBinaryCircuit_spec, foldl_cons_reverse]
  rfl

theorem binaryCircuitBits_decode {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) :
    let y := bits.map P.encode
    let T := clock P.coefficient P.degree y.length
    let m := gateCount (alphabetSize q a) (band y.length T) T
    decodeStream (binaryCircuitBits P bits b) =
      some (m+3, tape (recordsCircuit b (P.deterministic.realizingCircuit y T))) := by
  dsimp only
  rw [binaryCircuitBits_spec]
  apply decodeStream_spec
  · have hm := Nat.lt_size_self
      (gateCount (alphabetSize q a) (band (bits.map P.encode).length
        (clock P.coefficient P.degree (bits.map P.encode).length))
        (clock P.coefficient P.degree (bits.map P.encode).length) + 4)
    apply lt_of_le_of_lt (by omega) (hm.trans_le _)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  · exact (emitted_record_budget P.deterministic (bits.map P.encode)
      (clock P.coefficient P.degree (bits.map P.encode).length) b).2.2.2

end Grid.TimeCircuit
