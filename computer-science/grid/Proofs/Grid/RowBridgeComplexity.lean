import Grid.RowBridgeCompose

/-! Working storage and final framed length. The source generator
uses its own area during a replay; the adapter retains the prefix
registers together with the parameters needed for the output format. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

theorem rows_at_most_twice (n : ℕ) (xs : List Record) :
    (rows n xs).length ≤ 2*xs.length := by
  rw [rows,List.length_map]
  induction xs with
  | nil => exact Nat.zero_le _
  | cons r t ih =>
    rw [List.cons_bind,List.length_append,List.length_cons,Nat.mul_succ]
    have h := (rawRecord_shape r).1
    omega

def outputBound (n w records : ℕ) :=
  2*n+4*records+w+10 + n*(w+1) + (2*records)*(3+5*(2*w+11))

theorem framed_length_bound (n w : ℕ) (xs : List Record) (hn : n < 2 ^ w)
    (href : Grid.RowTransfer.References n xs) (hc : xs.length ≤ 2^(w+2)) :
    let rs := rows n xs
    (Grid.BookTape.tape (printedBound n rs.length) n (points n) rs).length ≤
      outputBound n w xs.length := by
  dsimp only
  let t := (rows n xs).length
  let L := (streamBits n w xs).length
  let B := printedBound n t
  have H := printed_length n xs href
  have ht := rows_at_most_twice n xs
  have hL : L.size ≤ 2*w+8 := source_length_word n w xs hc
  have hmax : max w L.size ≤ 2*w+8 := max_le (by omega) hL
  have hrLength : t ≤ L := counted_rows n w xs
  have hRef : Grid.BookTape.referenceWidth B ≤ 2*w+11 := by
    have H := refWidth_bound n w L hn hrLength
    rw [refWidth_eq] at H
    exact H.trans (Nat.add_le_add_right hmax 3)
  have hheader : width n ≤ w+1 := by
    have H := (printHeader_bound n w t L hn hrLength).2.2.2.1
    rwa [headerWidth_eq] at H
  have hdir := Nat.mul_le_mul_left n hheader
  have hrows : t*(3+5*Grid.BookTape.referenceWidth B) ≤
      (2*xs.length)*(3+5*(2*w+11)) :=
    Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hRef) 3)
  change _ ≤ B+t+n+width n+6+n*width n+t*(3+5*Grid.BookTape.referenceWidth B) at H
  have hscalar : B+t+n+width n+6 ≤ 2*n+4*xs.length+w+10 := by
    change n+t+3+t+n+width n+6 ≤ _
    omega
  exact H.trans (Nat.add_le_add (Nat.add_le_add hscalar hdir) hrows)

theorem circuit_framed_length {q a r : ℕ} {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) (output : List Bool) (h : circuitBook P bits p = some output) :
    let n := (bits.map P.encode).length
    let S := Grid.TimeCircuit.alphabetSize q a
    let T := Grid.TimeCircuit.clock P.coefficient P.degree n
    let m := Grid.TimeCircuit.gateCount S (Grid.Complexity.CookTableau.band n T) T
    let w := Grid.CircuitRun.capacity S P.coefficient P.degree n
    output.length ≤ outputBound (m+3) w (2*m+4) := by
  rw [circuitBook_spec] at h
  rw [← Option.some.inj h]
  dsimp only
  let n := (bits.map P.encode).length
  let T := Grid.TimeCircuit.clock P.coefficient P.degree n
  let C := P.deterministic.realizingCircuit (bits.map P.encode) T
  have hb := framed_length_bound _
    (Grid.CircuitRun.capacity (Grid.TimeCircuit.alphabetSize q a) P.coefficient P.degree n)
    (recordsCircuit p C)
    ((Nat.le_succ _).trans_lt ((Grid.TimeCircuit.control_gate_bound ..).trans_lt (Grid.CircuitRun.capacity_fits ..)))
    (Grid.RowTransfer.circuit_refs p C) (circuit_records_fit P bits p)
  rw [Grid.TimeCircuit.emitted_record_count] at hb
  exact hb

theorem graph_framed_length {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) (output : List Bool) (h : graphBook M bits = some output) :
    let n := Grid.LogGraph.vertexCount M bits.length+3
    let w := Grid.LogGraph.Tape.wordBits M bits.length
    output.length ≤ outputBound n w (2*Grid.LogGraph.polynomialScale M bits.length) := by
  rw [graphBook_spec] at h
  rw [← Option.some.inj h]
  dsimp only
  have hb := framed_length_bound _ _ _
    (Grid.LogGraph.Tape.header_fits M bits)
    (by rw [Grid.LogGraph.signedRecords_eq]; exact Grid.RowTransfer.graph_refs _ _ _)
    (graph_records_fit M bits)
  apply hb.trans
  have hc := (Grid.LogGraph.records_resource M bits.get).1
  unfold outputBound
  gcongr

theorem graph_resident_with_adapter {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) (S : Grid.LogGraph.Run.Scratch (Grid.LogGraph.Tape.wordBits M bits.length)) :
    let w := Grid.LogGraph.Tape.wordBits M bits.length
    let k := 2*(states+M.factor+1+(alphabet*M.factor+2))+9
    (Grid.LogGraph.Run.observeBounds M bits).1 + S.payload.length + workspace w ≤
      (Grid.LogGraph.Tape.workspaceConstant M + 26*k+172)*Grid.LogGraph.logWidth bits.length := by
  dsimp only
  let L := Grid.LogGraph.logWidth bits.length
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  let k := 2*(states+M.factor+1+(alphabet*M.factor+2))+9
  let w := Grid.LogGraph.Tape.wordBits M bits.length
  have hk : w ≤ k*L := by
    let a := states+M.factor+1
    let b := alphabet*M.factor+2
    have ha : a ≤ a*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hL
    have h9 : 9 ≤ 9*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 9 hL
    calc
      w = 2*(a+b*L)+9 := rfl
      _ ≤ 2*(a*L+b*L)+9*L :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ha _)) h9
      _ = k*L := by dsimp [k,a,b]; ring
  have h := Grid.LogGraph.Run.observed_bound M bits S
  change _ ≤ Grid.LogGraph.Tape.workspaceConstant M * L at h
  change _ + _ + workspace w ≤ (Grid.LogGraph.Tape.workspaceConstant M+26*k+172)*L
  unfold workspace adapterWidth
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem circuit_resident_with_adapter (w fixed : ℕ) :
    Grid.CircuitRun.storageBits w fixed + workspace w = 154*w+172+fixed := by
  unfold Grid.CircuitRun.storageBits workspace adapterWidth
  omega

end Grid.RowBridge
