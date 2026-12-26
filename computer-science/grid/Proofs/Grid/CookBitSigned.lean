import Grid.CookBitSignedCore

/-! The signed recognition instance uses the same compiled word clauses
as the matching target, with no intermediate parsing. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.Stream Complexity.ThreeSAT

def clauseWordFile (m k j : ℕ) (c : WordClause) : WordFile
  | .m => ofNat m
  | .k => ofNat k
  | .j => ofNat j
  | .a => c.1.1
  | .b => c.2.1.1
  | .c => c.2.2.1

def clauseWordRecord (m k j : ℕ) (c : WordClause) : WordRecord :=
  (.clause c.1.2 c.2.1.2 c.2.2.2,clauseWordFile m k j c)

private theorem clauseWordRecord_eq (out : ClauseStream) (c : WordClause)
    (j : Fin out.clauses.length) (h : rawWordClause c = eraseClause (out.clauses.get j)) :
    forgetRecord (clauseWordRecord out.variableCount out.clauses.length j.val c) =
      clauseRecord j (out.formula j) := by
  rcases c with ⟨⟨x,p⟩,⟨y,q⟩,⟨z,r⟩⟩
  rcases he : out.clauses.get j with ⟨⟨x',p'⟩,⟨y',q'⟩,⟨z',r'⟩⟩
  simp only [he,rawWordClause,asRaw,eraseClause,eraseLit,Prod.mk.injEq] at h
  obtain ⟨⟨hx,hp⟩,⟨hy,hq⟩,⟨hz,hr⟩⟩ := h
  unfold ClauseStream.formula
  rw [he]
  simp only [forgetRecord,clauseWordRecord,clauseRecord,hp,hq,hr]
  congr 1
  funext k
  cases k <;> simp [forgetFile,clauseWordFile,load,hx,hy,hz]

private def numberedWordRecords (out : BinaryClauses) : Scan (List WordRecord) :=
  Scan.each out.clauses.length fun j =>
    let read := Scan.get out.clauses j
    ⟨[clauseWordRecord out.arity out.clauses.length j.val read.value],read.visits+1⟩

private theorem singleton_fold {α β : Type} (xs : List α) (f : α → β) :
    xs.bind (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.cons_bind,ih]

theorem numberedWordRecords_correct (out : BinaryClauses) (spec : ClauseStream)
    (ha : out.arity = spec.variableCount)
    (hc : out.clauses.map rawWordClause = spec.clauses.map eraseClause) :
    (numberedWordRecords out).value.map forgetRecord =
      (List.finRange spec.clauses.length).map (fun j => clauseRecord j (spec.formula j)) := by
  have hn := congrArg List.length hc
  simp only [List.length_map] at hn
  simp only [numberedWordRecords,Scan.each_value,Scan.get_value,singleton_fold,List.map_map,Function.comp_def]
  apply List.ext_get
  · simp [hn]
  · intro j h₁ h₂
    simp only [List.get_map,List.get_finRange]
    have hj₁ : j < out.clauses.length := by simpa using h₁
    have hj₂ : j < spec.clauses.length := by simpa using h₂
    have hv : rawWordClause (out.clauses.get ⟨j,hj₁⟩) =
        eraseClause (spec.clauses.get ⟨j,hj₂⟩) := by
      have hh := congrArg (fun l => l.get? j) hc
      simp only [List.get?_map,List.get?_eq_get hj₁,List.get?_eq_get hj₂] at hh
      exact Option.some.inj hh
    have hs := clauseWordRecord_eq spec (out.clauses.get ⟨j,hj₁⟩) ⟨j,hj₂⟩ hv
    refine Eq.trans ?_ hs
    exact congrArg forgetRecord
      (congrArg₂ (fun m k => clauseWordRecord m k j (out.clauses.get ⟨j,hj₁⟩)) ha hn)

def signedWords (out : BinaryClauses) : Scan (List WordRecord) :=
  let guards := (preamble out.arity out.clauses.length).map rememberRecord
  Scan.append ⟨guards,7*guards.length+1⟩ (numberedWordRecords out)

theorem signedWords_correct (out : BinaryClauses) (spec : ClauseStream)
    (ha : out.arity = spec.variableCount)
    (hc : out.clauses.map rawWordClause = spec.clauses.map eraseClause) :
    (signedWords out).value.map forgetRecord = recordsFormula spec.formula := by
  have hn := congrArg List.length hc
  simp only [List.length_map] at hn
  simp only [signedWords,Scan.append_value,List.map_append,List.map_map,Function.comp_def,
    forget_remember,List.map_id,numberedWordRecords_correct out spec ha hc,
    recordsFormula]
  rw [ha,hn]
  simp

def compileSignedInput (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (List Bool) :=
  let step := compileWordClauses P zero one input T
  let out := step.value
  let source := signedWords out
  let w := numericWidth (out.arity+out.clauses.length+4)+6
  let bits := signedStream (out.arity+out.clauses.length+3) w source.value
  ⟨bits.value,step.visits+source.visits+bits.visits⟩

theorem compileSignedInput_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    (compileSignedInput P zero one input T).value =
      streamBits (m+k+3) ((m+k+4).size+6) (recordsFormula out.formula) := by
  have hh := compileWordClauses_correct P zero one input T
  dsimp only at hh
  have hn := congrArg List.length hh.2
  simp only [List.length_map] at hn
  unfold compileSignedInput
  dsimp only
  rw [signedStream_value,signedWords_correct _ _ hh.1 hh.2,hh.1,hn,numericWidth_eq]

theorem compileSignedInput_decoded (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    decodeStream (compileSignedInput P zero one input T).value =
      some (m+k+3,tape (recordsFormula out.formula)) := by
  dsimp only
  rw [compileSignedInput_value]
  apply decodeStream_spec
  · refine (Nat.lt_succ_self _).trans_le ?_
    have h := Nat.lt_size_self ((emit P zero one input T).variableCount+
      (emit P zero one input T).clauses.length+4)
    exact h.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  · exact (formula_space (emit P zero one input T).formula).2.2.2

theorem source_signed_recognition (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let out := emit P zero one input T
    let m := out.variableCount
    let k := out.clauses.length
    decodeStream (compileSignedInput P zero one input T).value =
      some (m+k+3,tape (recordsFormula out.formula)) ∧
    realizes (m+k+3) 2 2 3 (m+k+4) (recordsFormula out.formula)
      (¬∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) := by
  dsimp only
  refine ⟨compileSignedInput_decoded P zero one input T,?_⟩
  rw [← emit_correct P zero one input T]
  exact unsat_reduction _

end Grid.Pipeline.Binary
