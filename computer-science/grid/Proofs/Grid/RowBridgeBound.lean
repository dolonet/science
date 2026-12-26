import Grid.RowBridgeLengths

/-! The adapter's resident registers can be charged while the source
writer is still executing. The receiver of emitted bits is external.
The source emission bound controls the first pass count. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

def adapterWidth (w : ℕ) := 2*w+12

def headerWords (n terms : ℕ) : List ℕ :=
  [n,terms,printedBound n terms,headerWidth n,refWidth (printedBound n terms)]

theorem headerWords_fits (n w : ℕ) (xs : List Record) (hn : n < 2^w)
    (hc : xs.length ≤ 2^(w+2)) :
    ∀ x ∈ headerWords n (rows n xs).length, x.size ≤ adapterWidth w := by
  let t := (rows n xs).length
  let L := (streamBits n w xs).length
  have ht : t ≤ L := counted_rows n w xs
  have hL : L.size ≤ 2*w+8 := source_length_word n w xs hc
  have hw : w ≤ 2*w+8 := by omega
  have hmax : max w L.size ≤ 2*w+8 := max_le hw hL
  have hn' := Nat.size_le.mpr hn
  have hwidth : headerWidth n ≤ w+1 := (printHeader_bound n w t L hn ht).2.2.2.1
  have href : refWidth (printedBound n t) ≤ max w L.size+3 := refWidth_bound n w L hn ht
  have hb : (printedBound n t).size ≤ refWidth (printedBound n t) := by
    rw [refWidth_eq, Grid.BookTape.referenceWidth]
    exact Nat.size_le_size (Nat.le_add_right ..)
  unfold headerWords
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,and_true]
  change n.size ≤ _ ∧ t.size ≤ _ ∧ (printedBound n t).size ≤ _ ∧
    (headerWidth n).size ≤ _ ∧ (refWidth (printedBound n t)).size ≤ _ ∧ (ℕ → True)
  have hx (j : ℕ) : j.size ≤ j := Nat.size_le.mpr (Nat.lt_two_pow j)
  unfold adapterWidth
  have h₁ := Nat.size_le_size ht
  have h₂ := hx (headerWidth n)
  have h₃ := hx (refWidth (printedBound n t))
  exact ⟨by omega,by omega,by omega,by omega,by omega,fun _ => trivial⟩

def headerPayload (w n terms : ℕ) : List Bool :=
  ((headerWords n terms).map (encode (adapterWidth w))).join

theorem headerPayload_length (w n terms : ℕ) :
    (headerPayload w n terms).length = 5 * adapterWidth w := by
  unfold headerPayload
  rw [join_length_uniform _ (adapterWidth w),List.length_map]
  · rfl
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact encode_length ..

def workspace (w : ℕ) := 13 * adapterWidth w + 16

/-- Both passes may be described on the same input prefix. The first
retains a count, and the second retains the five header words. The
joint allocation includes both kinds of register. -/
theorem live_adapter {σ : Type} (use : Consume σ) (n w k : ℕ) (xs : List Record) (out : σ)
    (hc : xs.length ≤ 2^(w+2)) :
    let l := (streamBits n w xs).take k
    let s := l.foldl (scanBit use) (startScan out)
    let c := observedCount (l.foldl countStep (startScan 0))
    let words := scanWorkspace w s ++ headerPayload w n (rows n xs).length ++ encode (adapterWidth w) c
    words.length+16 ≤ workspace w ∧ c.size ≤ adapterWidth w := by
  dsimp only
  simp only [List.length_append,headerPayload_length,encode_length,workspace]
  have hw := (scanWorkspace_fits use n w k xs out).1
  have hn : w.size ≤ w := Nat.size_le.mpr (Nat.lt_two_pow w)
  have hl := (parser_and_count n w k xs).2.trans (source_length_word n w xs hc)
  unfold adapterWidth
  omega

theorem circuit_adapter_width {q a r : ℕ} {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L) (n : ℕ) :
    workspace (Grid.CircuitRun.capacity (Grid.TimeCircuit.alphabetSize q a) P.coefficient P.degree n) =
      13*(2*((2*P.degree+2)*(n+1).size +
        (Grid.TimeCircuit.scaleConstant (Grid.TimeCircuit.alphabetSize q a)
          P.coefficient P.degree).size+7)+12)+16 := by
  simp [workspace,adapterWidth,Grid.CircuitRun.capacity]

theorem graph_adapter_width {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet) (n : ℕ) :
    workspace (Grid.LogGraph.Tape.wordBits M n) =
      13*(2*(2*(states+M.factor+1+(alphabet*M.factor+2)*Grid.LogGraph.logWidth n)+9)+12)+16 := by
  rfl

end Grid.RowBridge
