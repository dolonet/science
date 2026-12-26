import Grid.CookBitSignedRunPacked

/-! The exact signed stream with the preparation and packed-record traversal
cost paid on the same invocation. -/
namespace Grid.Pipeline.Binary
open Complexity.Stream Complexity.CookTableau

def runSignedPackedSource (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let source := compileWordClauses P zero one input T
  let records := prepareSigned source.value
  let bits := signedPackedStream records.value
  ⟨bits.value,source.visits+records.visits+bits.visits⟩

theorem runSignedPackedSource_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (runSignedPackedSource P zero one input T).value = (compileSignedInput P zero one input T).value := by
  exact (signedPackedStream_value (prepareSigned (compileWordClauses P zero one input T).value).value).trans
    (runSignedSource_value P zero one input T)

def signedPackedSourceCharge (q a r n T : ℕ) : ℕ :=
  let U := signedSourceCap q a r n T
  signedSourceCharge q a r n T+2*U*signedPackedExtra U

theorem runSignedPackedSource_cost (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (runSignedPackedSource P zero one input T).visits ≤
      signedPackedSourceCharge q a P.instructions.length input.length T := by
  let source := compileWordClauses P zero one input T
  let U := signedSourceCap q a P.instructions.length input.length T
  let prep := prepareSigned source.value
  have H := signedSourceInput_bounds P zero one input T
  have hp := prepareSigned_bounds source.value (U:=U) H.1 H.2
  have hx := signedPackedStream_extra prep.value (U:=U) hp.2
  have hz : prep.value.records.length ≤ 2*U := by
    change (prepareSigned source.value).value.records.length ≤ 2*U
    rw [prepareSigned_length]
    have h : source.value.arity+source.value.clauses.length+8 ≤ U := H.1
    omega
  have he := Nat.mul_le_mul_right (signedPackedExtra U) hz
  have hc := runSignedSource_cost P zero one input T
  change source.visits+prep.visits+(signedPreparedStream prep.value).visits ≤ _ at hc
  change source.visits+prep.visits+(signedPackedStream prep.value).visits ≤
    signedSourceCharge q a P.instructions.length input.length T+2*U*signedPackedExtra U
  omega

theorem runSignedPackedSource_recognition (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    decodeStream (runSignedPackedSource P zero one input T).value =
      some (m+k+3,tape (recordsFormula out.formula)) ∧
    realizes (m+k+3) 2 2 3 (m+k+4) (recordsFormula out.formula)
      (¬∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) := by
  dsimp only
  rw [runSignedPackedSource_value P zero one input T]
  exact source_signed_recognition P zero one input T

end Grid.Pipeline.Binary
