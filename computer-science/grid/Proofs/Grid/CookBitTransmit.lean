import Grid.CookBitClauses

/-! The matching input is emitted directly from computed address words. -/
namespace Grid.Pipeline.Binary
open Complexity.ThreeSAT Complexity.CookTableau MatchCost

def numericWidth (n : ℕ) := if n = 0 then 0 else n.log2+1

@[simp] theorem numericWidth_eq (n : ℕ) : numericWidth n = n.size := by
  by_cases hn : n = 0
  · subst n
    rfl
  · rw [numericWidth,if_neg hn]
    exact Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_size.mpr ((Nat.le_log2 hn).mp le_rfl)))
      (Nat.size_le.mpr Nat.lt_log2_self)

private def putRawLit (w : ℕ) (l : RawLiteral) (rest : List Token) :=
  prefixDigits w l.1 (.sign l.2 :: rest)

private def putRawWords (w : ℕ) : List RawClause → List Token
  | [] => []
  | c :: tail => putRawLit w c.1 (putRawLit w c.2.1 (putRawLit w c.2.2 (putRawWords w tail)))

private theorem writeRaw_value (w : ℕ) (cs : List WordClause) :
    (writeWords w cs).value = putRawWords w (cs.map rawWordClause) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [writeWords,putRawWords,rawWordClause,writeLiteral,putRawLit,asRaw,ih]

private theorem putRaw_typed (cs : List (Clause n)) :
    putRawWords (n.size+1) (cs.map eraseClause) = putAll cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [putRawWords,eraseClause,putRawLit,eraseLit,putAll,putLit,ih]

def wordTransmit (arity : ℕ) (cs : List WordClause) : Scan (List Bool) :=
  let step := writeWords (numericWidth arity+1) cs
  let bits := Scan.bind step.value (fun t => ⟨t.bits,2⟩)
  ⟨bits.value,step.visits+bits.visits⟩

theorem wordTransmit_eq (out : ClauseStream) (cs : List WordClause)
    (h : cs.map rawWordClause = out.clauses.map eraseClause) :
    wordTransmit out.variableCount cs = scanTransmit out := by
  have ht := congrArg List.length h
  simp only [List.length_map] at ht
  have hv : (writeWords (numericWidth out.variableCount+1) cs).value =
      (scanPutAll out.clauses).value := by
    rw [writeRaw_value,h,numericWidth_eq,putRaw_typed,scanPutAll_value]
  have hc : (writeWords (numericWidth out.variableCount+1) cs).visits =
      (scanPutAll out.clauses).visits := by
    rw [writeWords_visits,scanPutAll_visits,ht,numericWidth_eq]
    ring
  unfold wordTransmit scanTransmit
  dsimp only
  rw [hv,hc]

structure BinaryClauses where
  arity : ℕ
  clauses : List WordClause

def compileWordClauses (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan BinaryClauses :=
  let r := P.instructions.length+a
  let B := band (inputSymbols zero one input).length T
  let W := maxWidth q a r B
  let C := scanTableau P zero one input T
  let step := scanWordClauses C.value W
  ⟨⟨baseVariables q a r T B + C.value.length*(W+1),step.value⟩,C.visits+step.visits⟩

theorem compileWordClauses_correct (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := (compileWordClauses P zero one input T).value
    let spec := emit P zero one input T
    out.arity = spec.variableCount ∧ out.clauses.map rawWordClause = spec.clauses.map eraseClause := by
  unfold compileWordClauses emit
  dsimp only
  rw [scanTableau_value,
    scanWordClauses_value _ _ (fun j => tableau_width _ _ _ _ (List.get_mem _ _ j.isLt))]
  exact ⟨rfl,rfl⟩

def compileMatchingInput (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let step := compileWordClauses P zero one input T
  let bits := wordTransmit step.value.arity step.value.clauses
  ⟨bits.value,step.visits+bits.visits⟩

theorem compileMatchingInput_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileMatchingInput P zero one input T).value = transmit (emit P zero one input T) := by
  have h := compileWordClauses_correct P zero one input T
  dsimp only at h
  unfold compileMatchingInput
  dsimp only
  rw [h.1,wordTransmit_eq _ _ h.2,scanTransmit_value]

end Grid.Pipeline.Binary
