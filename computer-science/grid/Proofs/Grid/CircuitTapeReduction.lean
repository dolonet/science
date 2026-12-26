import Grid.CircuitTapeSpace

/-! Composition at the boundary of the bit transducer. Register arithmetic,
symbol reading and literal output have separate finite schedules. The source
is a fixed deterministic one-tape decider with a specified polynomial clock. -/
namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream
open Grid.CircuitTape
open Grid.Succinct
variable {q a r : ℕ}

theorem emit_length_bound (w n : ℕ) (xs : List Record) :
    (streamBits n w xs).length ≤ 2*w+1 + xs.length * (2*(3*(w+2)+1)) := by
  have h : (xs.bind (recordBits w)).length ≤ xs.length * (2*(3*(w+2)+1)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.cons_bind, List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (record_length w a) ih).trans (by omega)
  unfold streamBits rowHeader
  simp only [List.length_append, Grid.ScanDigits.unary, List.length_replicate,
    List.length_singleton, Grid.ScanDigits.encode_length]
  omega

/-- A common word width for the clock, the layout and the external gate
index, the word decoder, the binary source cursor, the signed expression
stack, and the signed address writer. -/
theorem binary_registers {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) :
    let n := bits.length
    let S := alphabetSize q a
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let W := wordWidth S P.coefficient P.degree n
    (∀ p : Fin (band n T), (p.val-T).size ≤ W) ∧
    (∀ j, (((Grid.ScanDigits.Cursor.mk bits 0).skip j).position).size ≤ W) ∧
    (∀ j ≤ P.degree, ((n+1)^j).size ≤ W) ∧
    (∀ i : Fin m, i.val.size ≤ W ∧
      (addressRegisters (splitAddress i)).length ≤ 4 ∧
      ∀ a ∈ addressRegisters (splitAddress i), a.size ≤ W) ∧
    (∀ z ∈ recordsCircuit b (P.deterministic.realizingCircuit (bits.map P.encode) T),
      fitsStack W z) ∧
    signedWidth m ≤ W ∧
    W ≤ (2*P.degree+2)*(n+1).size + (scaleConstant S P.coefficient P.degree).size + 7 := by
  dsimp only
  let S := alphabetSize q a
  let n := bits.length
  let T := clock P.coefficient P.degree n
  let B := band n T
  let m := gateCount S B T
  let W := wordWidth S P.coefficient P.degree n
  let U := controlBound S P.coefficient P.degree n
  have hm : m+4 ≤ U := control_gate_bound S P.coefficient P.degree n
  have hS : 0 < S := by
    simp only [S, alphabetSize]
    exact Nat.mul_pos (Nat.zero_lt_of_lt P.machine.blank.isLt) (Nat.succ_pos _)
  have hc := clock_registers S P.coefficient P.degree n hS
  have hb : B ≤ U := hc 0 (Nat.zero_le _) B (by simp [B,T])
  have hn : n ≤ U := hc 0 (Nat.zero_le _) n (by simp)
  have hw : U.size ≤ W := Nat.le_add_right ..
  obtain ⟨hl, _, hg⟩ := layout_register_bits P.machine P.coefficient P.degree n
  refine ⟨?_, ?_, ?_, ?_, ?_, hl, wordWidth_logarithmic ..⟩
  · intro p
    have hp : p.val-T ≤ B := (Nat.sub_le ..).trans p.isLt.le
    exact (Nat.size_le_size (hp.trans hb)).trans hw
  · intro i
    exact (readBit_cursor_bound bits i).trans ((Nat.size_le_size hn).trans hw)
  · intro i hi
    have H := hc i hi ((n+1)^i) (by simp)
    exact (Nat.size_le_size H).trans hw
  · intro i
    exact ⟨(Nat.size_le_size (i.isLt.le.trans ((Nat.le_add_right _ _).trans hm))).trans hw,
      hg i⟩
  · intro z hz blk hblk e he
    have h := (circuit_space b (P.deterministic.realizingCircuit (bits.map P.encode) T)).2.2.2
    obtain ⟨hp, hx⟩ := h z hz blk hblk e he
    refine ⟨hp, hx.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    simpa only [signedWidth, n, List.length_map] using hl

/-- The allocated words cover the layout/clock (14), the decoded address (4),
the local branch and its references (12), the input and arithmetic scratch
(10), the signed record (6), the signed expression stack (34), and the
binary output counters (4). The fixed control tags are external to these
integer words. -/
def workspaceBits (W : ℕ) := (14+4+12+10+6+34+4)*W + 16

theorem workspace_logarithmic (S c d n : ℕ) :
    workspaceBits (wordWidth S c d n) ≤
      84*((2*d+2)*(n+1).size + (scaleConstant S c d).size + 7)+16 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 84 (wordWidth_logarithmic S c d n)) 16

theorem binary_recognition {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (b : Bool) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let W := wordWidth S P.coefficient P.degree n
    ∃ ys : List Grid.Complexity.Row.Cube,
      decodeStream (binaryCircuitBits P bits b) = some (m+3,ys) ∧
      (binaryCircuitBits P bits b).length ≤ 2*W+1 + (2*m+4)*(2*(3*(W+2)+1)) ∧
      Clean (Grid.Complexity.Row.cells (m+3)) (prune ys.toFinset) ∧
      (∀ u ∈ prune ys.toFinset, bounded (if b then 2 else 1) (if b then 1 else 2) 3 u) ∧
      (∀ mode, models (Grid.Complexity.Row.cells (m+3)) ys.toFinset ∈ Recognition.family (Grid.Complexity.Row.length (m+3)) mode ↔ L bits) ∧
      (Grid.Dictionary (Grid.Complexity.Row.cells (m+3)) (models (Grid.Complexity.Row.cells (m+3)) ys.toFinset) ↔ L bits) ∧
      (White.Closed (Grid.Complexity.Row.cells (m+3)) (models (Grid.Complexity.Row.cells (m+3)) ys.toFinset) ↔ L bits) := by
  dsimp only
  let S := alphabetSize q a
  let n := (bits.map P.encode).length
  let T := clock P.coefficient P.degree n
  let y := bits.map P.encode
  let m := gateCount S (band n T) T
  let W := wordWidth S P.coefficient P.degree n
  let C := P.deterministic.realizingCircuit y T
  let xs := recordsCircuit b C
  have ha : L bits ↔ P.machine.acceptsAt y T := by
    have H : L bits ↔ ∃ t ≤ T, P.machine.acceptsAt y t := by
      simpa only [T, n, y, List.length_map] using P.decides bits
    exact H.trans (P.deterministic.accepts_by P.stutters y T)
  have hr : realizes (m+3) (if b then 2 else 1) (if b then 1 else 2) 3 (m+4) xs (L bits) := by
    rw [show L bits = P.machine.acceptsAt y T from propext ha]
    exact deterministic_recognition P.deterministic y T b
  have hlen : xs.length = 2*m+4 := by
    exact emitted_record_count P.deterministic y T b
  have hb : binaryCircuitBits P bits b = streamBits (m+3) (signedWidth m) xs := by
    exact binaryCircuitBits_spec P bits b
  have hd : decodeStream (binaryCircuitBits P bits b) = some (m+3, tape xs) := by
    exact binaryCircuitBits_decode P bits b
  have hw : signedWidth m ≤ W := (layout_register_bits P.machine P.coefficient P.degree n).1
  refine ⟨tape xs, hd, ?_, hr.2⟩
  rw [hb]
  apply (emit_length_bound _ _ xs).trans
  rw [hlen]
  change 2*signedWidth m+1 + (2*m+4)*(2*(3*(signedWidth m+2)+1)) ≤
    2*W+1 + (2*m+4)*(2*(3*(W+2)+1))
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right hw _)) _)))

end Grid.TimeCircuit
