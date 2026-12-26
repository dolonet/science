import Grid.CookBitSignedRunPrepare

/-! Composition from the listed machine and its input to the actual signed
bytes. Register copies, range construction, binary arithmetic, and bit
writing are charged in addition to the upstream tableau/list meter. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.Stream

def signedPreparedStream (out : PreparedSigned) : Scan (List Bool) :=
  let w := out.header.width
  let head := writeAddress w out.header.cells []
  let body := Scan.bind out.records (signedRecord w)
  ⟨ScanDigits.unary w ++ head.value ++ body.value,2*w+2+head.visits+body.visits⟩

theorem signedPreparedStream_visits (out : PreparedSigned) :
    (signedPreparedStream out).visits =
      (signedStream (value out.header.cells) out.header.width out.records).visits := by
  simp only [signedPreparedStream,signedStream,writeAddress_visits]

theorem signedPreparedStream_value (out : PreparedSigned) :
    (signedPreparedStream out).value =
      streamBits (value out.header.cells) out.header.width (out.records.map forgetRecord) := by
  simp [signedPreparedStream,streamBits,rowHeader,List.map_bind,Function.comp_def]

def runSignedSource (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let source := compileWordClauses P zero one input T
  let records := prepareSigned source.value
  let bits := signedPreparedStream records.value
  ⟨bits.value,source.visits+records.visits+bits.visits⟩

theorem runSignedSource_value (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) : (runSignedSource P zero one input T).value = (compileSignedInput P zero one input T).value := by
  let out := (compileWordClauses P zero one input T).value
  let spec := emit P zero one input T
  have hc : out.arity = spec.variableCount ∧ out.clauses.map rawWordClause =
        spec.clauses.map eraseClause := compileWordClauses_correct P zero one input T
  have hn := congrArg List.length hc.2
  simp only [List.length_map] at hn
  change (signedPreparedStream (prepareSigned out).value).value = _
  rw [signedPreparedStream_value,prepareSigned_header,prepareSignedHeader_cells,prepareSignedHeader_width,
    prepareSigned_records _ _ hc.1 hc.2,hc.1,hn,compileSignedInput_value]

theorem runSignedSource_recognition (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    decodeStream (runSignedSource P zero one input T).value =
      some (m+k+3,tape (recordsFormula out.formula)) ∧
    realizes (m+k+3) 2 2 3 (m+k+4) (recordsFormula out.formula)
      (¬∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) := by
  dsimp only
  rw [runSignedSource_value]
  exact source_signed_recognition P zero one input T

private theorem numericWidth_le (n : ℕ) : n.size ≤ n+1 := by
  rw [← numericWidth_eq]
  unfold numericWidth
  split
  · omega
  · exact Nat.add_le_add_right (Nat.log2_le_self _) 1

private theorem signedStream_width_mono {w W : ℕ} (hw : w ≤ W) (N K : ℕ) :
    signedStreamCharge w N K ≤ signedStreamCharge W N K := by
  have hl : signedLitCharge w N ≤ signedLitCharge W N := by unfold signedLitCharge; omega
  let B := fun l => 2*(2*((3*(3*l+2)+1)+(3*(3*l+2)+1))+1+2)+1+1
  let R := fun l => 2*(3*B l+2)+1
  change 5*w+3+(K*(3*R (signedLitCharge w N)+2)+1) ≤ 5*W+3+(K*(3*R (signedLitCharge W N)+2)+1)
  have hc : R (signedLitCharge w N) ≤ R (signedLitCharge W N) := by dsimp [R,B]; omega
  have h := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hc) 2)
  omega

def signedSourceCap (q a r n T : ℕ) : ℕ :=
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  N*(3*W+2)+(baseVariables q a v T B+N*(W+1))+clauseWordCap q a r n T+8

def signedSourceCharge (q a r n T : ℕ) : ℕ :=
  let U := signedSourceCap q a r n T
  compileWordCharge q a r n T+signedPrepareCharge U+signedStreamCharge (U+6) U (2*U)

theorem signedSourceInput_bounds (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) :
    let out := (compileWordClauses P zero one input T).value
    let U := signedSourceCap q a P.instructions.length input.length T
    out.arity+out.clauses.length+8 ≤ U ∧ ∀ c ∈ out.clauses, clauseWordsFit U c := by
  let out := (compileWordClauses P zero one input T).value
  let spec := emit P zero one input T
  let U := signedSourceCap q a P.instructions.length input.length T
  have hc : out.arity = spec.variableCount ∧ out.clauses.map rawWordClause =
        spec.clauses.map eraseClause := compileWordClauses_correct P zero one input T
  have hn := congrArg List.length hc.2
  simp only [List.length_map] at hn
  have hb := emit_bounds P zero one input T
  dsimp only at hb
  have hu : out.arity+out.clauses.length+8 ≤ U := by
    rw [hc.1,hn]
    dsimp only [U,signedSourceCap]
    have hm := hb.2
    have hk := hb.1
    change spec.variableCount ≤ _ at hm
    change spec.clauses.length ≤ _ at hk
    omega
  have ha : clauseWordCap q a P.instructions.length input.length T ≤ U := by
    dsimp only [U,signedSourceCap]
    omega
  exact ⟨hu,fun c hm => clauseWordsFit_mono ha (compileWords_fit P zero one input T c hm)⟩

theorem runSignedSource_cost (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) :
    (runSignedSource P zero one input T).visits ≤ signedSourceCharge q a P.instructions.length input.length T := by
  let out := (compileWordClauses P zero one input T).value
  let U := signedSourceCap q a P.instructions.length input.length T
  have H := signedSourceInput_bounds P zero one input T
  have hu : out.arity+out.clauses.length+8 ≤ U := H.1
  have hp := prepareSigned_bounds out hu H.2
  let p := (prepareSigned out).value
  have hlen : p.records.length ≤ 2*U := by rw [prepareSigned_length]; omega
  have hw : p.header.width ≤ U+6 := by
    rw [prepareSigned_header,prepareSignedHeader_width]
    have hs := numericWidth_le (out.arity+out.clauses.length+4)
    omega
  have hs : (signedPreparedStream p).visits ≤ signedStreamCharge (U+6) U (2*U) := by
    rw [signedPreparedStream_visits]
    exact (signedStream_visits _ _ _ hlen hp.2).trans (signedStream_width_mono hw U (2*U))
  exact Nat.add_le_add (Nat.add_le_add (compileWordClauses_visits P zero one input T) hp.1) hs

end Grid.Pipeline.Binary
