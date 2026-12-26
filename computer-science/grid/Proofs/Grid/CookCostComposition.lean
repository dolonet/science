import Grid.CookCostPipeline
import Grid.OutputDecoder

/-! Composition from the source word through the actual token format to
the matching meter and the printed table instance. -/
namespace Grid.Pipeline
open Complexity.CookTableau MatchCost

def scanClauseStream (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan ClauseStream :=
  let r := P.instructions.length+a
  let B := band (inputSymbols zero one input).length T
  let W := maxWidth q a r B
  let C := scanTableau P zero one input T
  let step := scanNumbering (variableNumber q a r T B) C.value W
  ⟨⟨baseVariables q a r T B+C.value.length*(W+1),step.value⟩,
    C.visits+step.visits⟩

@[simp] theorem scanClauseStream_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanClauseStream P zero one input T).value = emit P zero one input T := by
  unfold scanClauseStream emit
  dsimp only
  rw [scanTableau_value,
    scanNumbering_value _ _ _ (fun j => tableau_width _ _ _ _ (List.get_mem _ _ j.isLt))]
  rfl

theorem scanClauseStream_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanClauseStream P zero one input T).visits ≤ completeCharge q a P.instructions.length input.length T := by
  have h := scanComplete_visits P zero one input T
  unfold scanComplete at h
  dsimp only at h
  unfold scanClauseStream
  dsimp only
  exact (Nat.le_add_right _ _).trans h

/-- Only this typed composition is used to get the matching output.
The alternate fixed-width Cook payload is never passed to its parser. -/
def scanPipeline (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    Scan (Option (List Bool)) :=
  let cs := scanClauseStream P zero one input T
  let source := scanTransmit cs.value
  let out := printed source.value
  ⟨out.1,cs.visits+source.visits+out.2⟩

@[simp] theorem scanPipeline_value (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanPipeline P zero one input T).value = (printed (transmit (emit P zero one input T))).1 := by
  simp [scanPipeline]

theorem scanPipeline_decoded (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let F := parsed (emit P zero one input T)
    (scanPipeline P zero one input T).value.bind readOutput =
      some ((ThreeMatching.generatedRow F).1,ThreeMatching.generatedRowBits F,
        (ThreeMatching.generatedRow F).2.2) := by
  rw [scanPipeline_value]
  exact output_table _

theorem scanPipeline_yes (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) :
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      Complexity.Targets.budgetYes (parsed (emit P zero one input T)) full :=
  (machine_to_table P zero one input T).2.1 full

private theorem matchingCharge_mono {a b : ℕ} (h : a ≤ b) :
    totalCharge a ≤ totalCharge b := by
  unfold totalCharge inputCharge solveCharge maxVertices maxSide maxRows maxBudget
    edgeCharge trialCharge tableCharge coverCharge bitCharge holeCharge allowedCharge pointCharge
  simp only [maxVertices,maxSide]
  gcongr

def matchingInputBound (K V : ℕ) : ℕ := 2*(K*(3*(V+3)))

private theorem size_polynomial (n : ℕ) : n.size ≤ n+1 :=
  Nat.size_le.mpr ((Nat.lt_succ_self n).trans_le
    ((Nat.le_succ (n+1)).trans (Estimates.twoPow (n+1))))

theorem input_bound (out : ClauseStream) {K V : ℕ}
    (hk : out.clauses.length ≤ K) (hv : out.variableCount ≤ V) :
    (transmit out).length ≤ matchingInputBound K V := by
  rw [transmit_length,matchingInputBound]
  have hw := (Nat.size_le_size hv).trans (size_polynomial V)
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk (Nat.mul_le_mul_left 3
    (by omega : out.variableCount.size+2 ≤ V+3)))

def pipelineCharge (q a r n T : ℕ) : ℕ :=
  let B := band n T
  let W := maxWidth q a (r+a) B
  let N := tableauBound q a (r+a) T B
  let V := baseVariables q a (r+a) T B+N*(W+1)
  let K := N*(3*W+2)
  completeCharge q a r n T + (K*(27*(V+1)+52)+2) + totalCharge (matchingInputBound K V)

theorem scanPipeline_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (scanPipeline P zero one input T).visits ≤ pipelineCharge q a P.instructions.length input.length T := by
  unfold scanPipeline pipelineCharge
  dsimp only
  rw [scanClauseStream_value,scanTransmit_value]
  have hb := emit_bounds P zero one input T
  dsimp only at hb
  have hc := scanClauseStream_visits P zero one input T
  have hword := (Nat.size_le_size hb.2).trans (size_polynomial _)
  have ht := (scanTransmit_visits (emit P zero one input T)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hb.1
      (Nat.add_le_add_right (Nat.mul_le_mul_left 27 hword) 52)) 2)
  have hm := (serialized_time_bound (transmit (emit P zero one input T))).trans
    (matchingCharge_mono (input_bound _ hb.1 hb.2))
  exact Nat.add_le_add (Nat.add_le_add hc ht) hm

end Grid.Pipeline
