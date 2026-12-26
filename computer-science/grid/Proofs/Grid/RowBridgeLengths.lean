import Grid.RowBridgeCount
import Grid.RowBridgeTargets

/-! Numeric bounds for the row adapter, independent of the source
generator. Its rows have three literal slots, and its control
registers fit the source word width and an output counter. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

theorem row_length {n : ℕ} (a : RawTerm) (ha : ∀ x ∈ a, x.2 < n) :
    (row n a).1.length + (row n a).2.length = a.length := by
  change (side n true a).length + (side n false a).length = a.length
  rw [Grid.RowTransfer.side_length _ _ _ ha, Grid.RowTransfer.side_length _ _ _ ha]
  clear ha
  induction a with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨p,v⟩ := h
    cases p <;> simp at ih ⊢ <;> omega

theorem output_rows_size (n : ℕ) (xs : List Record) (href : Grid.RowTransfer.References n xs) :
    ∀ a ∈ rows n xs, a.1.length+a.2.length ≤ 3 := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  rw [row_length t (href t ht)]
  obtain ⟨r,_,hr⟩ := List.mem_bind.mp ht
  exact (rawRecord_shape r).2 t hr

theorem rowTape_length {n w : ℕ} (rs : List (Grid.BookTape.RawRow n))
    (h : ∀ r ∈ rs, r.1.length+r.2.length ≤ 3) :
    (Grid.BookTape.rowTape w rs).length ≤ rs.length*(3+5*w) := by
  induction rs with
  | nil => simp [Grid.BookTape.rowTape]
  | cons a t ih =>
    have H := Nat.mul_le_mul_right w (h a (by simp))
    have ht := ih (fun r hr => h r (by simp [hr]))
    rw [Grid.BookTape.rowTape_cons,List.length_append,Grid.BookTape.rowBits_length,
      List.length_cons,Nat.succ_mul]
    rw [Nat.add_mul] at H
    omega

theorem printed_length (n : ℕ) (xs : List Record) (href : Grid.RowTransfer.References n xs) :
    let rs := rows n xs
    let B := printedBound n rs.length
    let w := Grid.BookTape.referenceWidth B
    (Grid.BookTape.tape B n (points n) rs).length ≤ B+rs.length+n+width n+6+
      n*width n+rs.length*(3+5*w) := by
  dsimp only
  rw [Grid.BookTape.tape_length]
  simp only [one_mul]
  have H := rowTape_length (w := Grid.BookTape.referenceWidth (printedBound n (rows n xs).length))
    (rows n xs) (output_rows_size n xs href)
  omega

theorem source_length_word (n w : ℕ) (xs : List Record) (hc : xs.length ≤ 2 ^ (w+2)) :
    (streamBits n w xs).length.size ≤ 2*w+8 := by
  apply Nat.size_le.mpr
  have H := Grid.TimeCircuit.emit_length_bound w n xs
  have hw : w ≤ 2^w := (Nat.lt_two_pow w).le
  have hp : 1 ≤ 2^w := Nat.one_le_pow w 2 (by decide)
  have h₁ : 2*w+1 < 2^(w+2) := by rw [pow_add]; change _ < 2^w*4; omega
  have h₂ : 2*(3*(w+2)+1) ≤ 2^(w+5) := by rw [pow_add]; change _ ≤ 2^w*32; omega
  have h₃ := Nat.mul_le_mul hc h₂
  rw [← pow_add] at h₃
  have he : w+2+(w+5) = 2*w+7 := by omega
  rw [he] at h₃
  have h₄ : 2^(w+2) ≤ 2^(2*w+7) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2*w+8 = (2*w+7)+1 by omega, pow_succ]
  have hn : (streamBits n w xs).length ≤ 2^(2*w+7)+2^(2*w+7) := by omega
  omega

theorem circuit_records_fit {q a r : ℕ} {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) :
    let S := Grid.TimeCircuit.alphabetSize q a
    let n := (bits.map P.encode).length
    let T := Grid.TimeCircuit.clock P.coefficient P.degree n
    let w := Grid.CircuitRun.capacity S P.coefficient P.degree n
    (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T)).length ≤ 2^(w+2) := by
  dsimp only
  rw [Grid.TimeCircuit.emitted_record_count,pow_add]
  have H := (Grid.TimeCircuit.control_gate_bound (Grid.TimeCircuit.alphabetSize q a)
    P.coefficient P.degree (bits.map P.encode).length).trans_lt (Grid.CircuitRun.capacity_fits ..)
  change _ ≤ 2^_ * 4
  omega

theorem graph_records_fit {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) :
    (Grid.LogGraph.signedRecords M bits.get).length ≤ 2^(Grid.LogGraph.Tape.wordBits M bits.length+2) := by
  let v := Grid.LogGraph.vertexCount M bits.length
  let k := Grid.LogGraph.labelBits M bits.length
  have hv : v ≤ 2^k := Grid.LogGraph.labels_fit M bits.length
  have hy : (Grid.LogGraph.signedRecords M bits.get).length ≤ v+4+v*v := by
    unfold Grid.LogGraph.signedRecords preamble
    simp only [List.length_append,List.length_cons,List.length_map,List.length_range,Nat.add_zero]
    have H := List.length_filterMap_le (fun p => Grid.LogGraph.nextRecord M bits.get p.1 p.2)
      (Grid.LogGraph.orderedPairs v)
    rw [Grid.LogGraph.orderedPairs_length] at H
    change (v+2).succ + ((Grid.LogGraph.orderedPairs v).filterMap
      (fun p => Grid.LogGraph.nextRecord M bits.get p.1 p.2)).length.succ ≤ v+4+v*v
    omega
  have hm := Nat.mul_le_mul hv hv
  have ha : 1 ≤ 2^(k+k) := Nat.one_le_pow _ 2 (by decide)
  rw [← pow_add] at hm
  have hb : 2^k ≤ 2^(k+k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have he : Grid.LogGraph.Tape.wordBits M bits.length+2 = k+k+11 := by
    change 2*k+9+2 = k+k+11
    omega
  rw [he,pow_add]
  change _ ≤ 2^(k+k)*2048
  omega

end Grid.RowBridge
