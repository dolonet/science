import Grid.RowBridgeBound

/-! Composition at the Book port. The tape produced by the two-pass
adapter is precisely the tape whose five membership predicates are
proved by the independently checked row transfer. -/
namespace Grid.RowBridge
open Grid.Physical Grid.Physical.Wire Grid.RowTransfer Grid.Complexity.Stream

def IsRecognitionOutput (src : Source) (n B : ℕ) (rs : List (Grid.BookTape.RawRow n))
    (p q : ℕ) (P : Prop) : Prop :=
  ∃ (hs : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B),
    let T := asPort hs hn hb hr
    let a := signedMethod p q
    bookBits src = some T.bits ∧
      (∀ m, Recognizes T (mode a) (searchAt a m) P) ∧
      Recognizes T (mode a) (invAt a) P ∧ Recognizes T (mode a) (dictAt a) P

theorem as_recognition_input (src : Source) {n w : ℕ} {xs : List Record}
    (hs : Writes src n w xs) (hpos : 0 < n) (hn : n < 2 ^ w)
    (href : References n xs) {p q w₀ N : ℕ} {P : Prop} (h : realizes n p q w₀ N xs P) :
    let rs := rows n xs
    IsRecognitionOutput src n (printedBound n rs.length) rs p q P := by
  let rs := rows n xs
  let B := printedBound n rs.length
  have hb : n ≤ B := by dsimp only [B,printedBound]; omega
  have hr : rs.length ≤ B := by dsimp only [B,printedBound]; omega
  have ht : Sized B rs := by
    intro x hx
    have H := output_rows_size n xs href x hx
    dsimp only [B,printedBound]
    omega
  obtain ⟨hbits,hm,hi,hd⟩ := agreed ht hpos hb hr h (raw_transfer href)
  refine ⟨ht,hpos,hb,hr,?_,hm,hi,hd⟩
  rw [hbits]
  exact bookBits_spec src hs hn href

open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard
variable {q a r : ℕ}

theorem circuit_recognition_output {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    let n := (bits.map P.encode).length
    let T := clock P.coefficient P.degree n
    let m := gateCount (alphabetSize q a) (band n T) T
    let rs := rows (m+3) (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))
    IsRecognitionOutput (circuitSource P bits p) (m+3) (printedBound (m+3) rs.length) rs
      (if p then 2 else 1) (if p then 1 else 2) (L bits) := by
  dsimp only
  let n := (bits.map P.encode).length
  let T := clock P.coefficient P.degree n
  let C := P.deterministic.realizingCircuit (bits.map P.encode) T
  have ha : L bits ↔ P.machine.acceptsAt (bits.map P.encode) T := by
    have H : L bits ↔ ∃ t ≤ T, P.machine.acceptsAt (bits.map P.encode) t := by
      simpa only [T,n,List.length_map] using P.decides bits
    exact H.trans (P.deterministic.accepts_by P.stutters (bits.map P.encode) T)
  have hc := deterministic_recognition P.deterministic (bits.map P.encode) T p
  apply as_recognition_input (circuitSource P bits p)
    (fun _ put out => Grid.CircuitRun.writeBinary_correct put P bits p out)
    (by omega)
    ((Nat.le_succ _).trans_lt ((control_gate_bound ..).trans_lt (Grid.CircuitRun.capacity_fits ..)))
    (Grid.RowTransfer.circuit_refs p C)
  rwa [propext ha]

theorem graph_recognition_output {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) :
    let n := Grid.LogGraph.vertexCount M bits.length+3
    let xs := Grid.LogGraph.signedRecords M bits.get
    let rs := rows n xs
    IsRecognitionOutput (graphSource M bits) n (printedBound n rs.length) rs 1 1
      (Grid.LogGraph.Accepts M bits.get) := by
  apply as_recognition_input (graphSource M bits)
    (fun _ put out => congrArg some (Grid.LogGraph.Run.run_value put M bits out))
    (by omega)
    (Grid.LogGraph.Tape.header_fits M bits)
    (by rw [Grid.LogGraph.signedRecords_eq]; exact Grid.RowTransfer.graph_refs _ _ _)
  exact Grid.LogGraph.list_input_reduction M bits

end Grid.RowBridge
