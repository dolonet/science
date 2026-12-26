import Grid.DirectoryReduction

/-! Framing the polynomial-time signed output. The two left folds
read the entire signed string. The directory printer emits one bit
per call of its receiver. -/
namespace Grid.DirectoryReduction
open Physical RowTransfer RowBridge Complexity.Stream
open Pipeline.Binary Complexity.CookTableau BudgetRun
variable {s a : ℕ}

def reframe (bits out : List Bool) := 2*bits.length+out.length

def printCap (U : ℕ) :=
  2*(2*(U+6)+1+2*U*(2*(3*(U+6+2)+1))) + outputBound U (U+6) (2*U)

theorem printed_size {m k : ℕ} (A : Complexity.ThreeSAT.Formula m k)
    (src : RowBridge.Source) (hs : Writes src (m+k+3) ((m+k+4).size+6) (recordsFormula A))
    {U : ℕ} (hu : m+k+8 ≤ U) :
    ∃ bits, bookBits src = some bits ∧
      reframe (streamBits (m+k+3) ((m+k+4).size+6) (recordsFormula A)) bits ≤ printCap U := by
  let w := (m+k+4).size+6
  have hn : m+k+3 < 2^w :=
    Nat.size_le.mp ((Nat.size_le_size (show m+k+3 ≤ m+k+4 by omega)).trans (Nat.le_add_right ..))
  have hl : (recordsFormula A).length = m+k+3+k := by
    simp [recordsFormula,preamble]; omega
  have hw : w ≤ U+6 := by
    have := BookTape.size_le_nat (m+k+4)
    dsimp only [w]
    omega
  have hc : (recordsFormula A).length ≤ 2^(w+2) := by
    rw [pow_add]
    omega
  have ht := framed_length_bound _ w _ hn (formula_refs A) hc
  have hi := TimeCircuit.emit_length_bound w (m+k+3) (recordsFormula A)
  have he := bookBits_spec src hs hn (formula_refs A)
  refine ⟨_,he,?_⟩
  apply Nat.add_le_add (Nat.mul_le_mul_left 2 (hi.trans ?_)) (ht.trans ?_)
  · change 2*w+1+_ ≤ _
    gcongr; omega
  · unfold outputBound
    gcongr <;> omega

theorem writer_bound (P : ListedMachine s a) (zero one : Fin a) (x : List Bool) (T : ℕ) :
    let U := signedSourceCap s a P.instructions.length x.length T
    let bits := runSignedPackedSource P zero one x T
    ∃ out, bookBits (signed P zero one x T) = some out ∧
      bits.visits + reframe bits.value out ≤
        signedPackedSourceCharge s a P.instructions.length x.length T + printCap U := by
  have hh := compileWordClauses_correct P zero one x T
  have he := congrArg List.length hh.2
  simp only [List.length_map] at he
  have hb := (signedSourceInput_bounds P zero one x T).1
  rw [hh.1,he] at hb
  obtain ⟨out,hv,hr⟩ := printed_size (emit P zero one x T).formula _
    (signed_writes P zero one x T) hb
  refine ⟨out,hv,Nat.add_le_add (runSignedPackedSource_cost P zero one x T) ?_⟩
  rw [runSignedPackedSource_value,compileSignedInput_value]
  exact hr

theorem signed_directory (P : ListedMachine s a) (zero one : Fin a) :
    ∃ C e : ℕ, ∀ x T,
      let bits := runSignedPackedSource P zero one x T
      (∃ out, bookBits (signed P zero one x T) = some out ∧
        bits.visits + reframe bits.value out ≤ C*(x.length+T+1)^e) ∧
      Output (signed P zero one x T) 2 2 3
        (¬∃ t ≤ T, P.toMachine.acceptsAt (inputSymbols zero one x) t) := by
  let r := P.instructions.length
  have hh : HasBound (signedPackedSourceCharge s a r) := signedPackedSourceCharge_polynomial s a r
  have hu : HasBound (signedSourceCap s a r) :=
    bound_of_le (signed_cap_le_charge s a r) hh
  have hc : HasBound (fun n _ => printCap n) := by
    have h₂ := bound_const 2
    have h₃ := bound_const 3
    have hw := bound_add bound_first (bound_const 6)
    have hr := bound_mul h₂ bound_first
    have h₁ := bound_const 1
    have hsrc := bound_add (bound_add (bound_mul h₂ hw) h₁)
      (bound_mul hr (bound_mul h₂ (bound_add (bound_mul h₃ (bound_add hw h₂)) h₁)))
    have hd := bound_add (bound_add (bound_add hr (bound_mul (bound_const 4) hr)) hw) (bound_const 10)
    have hs := bound_mul (bound_mul h₂ hr)
      (bound_add h₃ (bound_mul (bound_const 5) (bound_add (bound_mul h₂ hw) (bound_const 11))))
    exact bound_add (bound_mul h₂ hsrc)
      (bound_add (bound_add hd (bound_mul bound_first (bound_add hw h₁))) hs)
  obtain ⟨C,e,h⟩ := bound_add hh (bound_comp (f:=printCap) hc hu)
  refine ⟨C,e,fun x T => ⟨?_,from_tableau P zero one x T⟩⟩
  obtain ⟨out,hv,hr⟩ := writer_bound P zero one x T
  exact ⟨out,hv,hr.trans (h x.length T)⟩

end Grid.DirectoryReduction
