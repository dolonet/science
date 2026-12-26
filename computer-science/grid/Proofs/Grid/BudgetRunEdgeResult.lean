import Grid.BudgetRunEdgeOutput

/-! Composition from the source word compiler to the matching output
and the actual serialized-certificate verifier. -/
namespace Grid.BudgetRun
open MatchCost Pipeline Binary Complexity.CookTableau

private theorem metadataCharge_mono {w W k K : ℕ} (hw : w ≤ W) (hk : k ≤ K) :
    edgeMetadataCharge w k ≤ edgeMetadataCharge W K := by
  unfold edgeMetadataCharge compactWordCharge wordPrice
  gcongr

private theorem trialCharge_mono {u U m M k K : ℕ} (hu : u ≤ U) (hm : m ≤ M) (hk : k ≤ K) :
    trialEdgeCharge u m k ≤ trialEdgeCharge U M K := by
  unfold trialEdgeCharge sideCharge portCharge allowedEdgeCharge
  gcongr

theorem bitEdgesCharge_mono {w W k K : ℕ} (hw : w ≤ W) (hk : k ≤ K) :
    bitEdgesCharge w k ≤ bitEdgesCharge W K := by
  have ha : maxSide k ≤ maxSide K := by unfold maxSide; gcongr
  have hu : w+maxSide k+7*k+3 ≤ W+maxSide K+7*K+3 := by omega
  have ht := trialCharge_mono hu (Nat.mul_le_mul_left 3 hk) hk
  have hm := metadataCharge_mono hw hk
  have he : 3*(maxSide k*(10*maxSide k+4)+1) ≤ 3*(maxSide K*(10*maxSide K+4)+1) := by gcongr
  have ha3 := Nat.pow_le_pow_left ha 3
  have ho : candidatesCharge (maxSide k) ≤ candidatesCharge (maxSide K) := by
    unfold candidatesCharge Scan.eachCharge
    gcongr
  unfold bitEdgesCharge
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hm
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add ht he) 5) ha3)) 1) ho) 1

theorem bitMatchingRowsCharge_mono {w W k K : ℕ} (hw : w ≤ W) (hk : k ≤ K) :
    bitMatchingRowsCharge w k ≤ bitMatchingRowsCharge W K := by
  have ha : maxSide k ≤ maxSide K := by unfold maxSide; gcongr
  have hv : maxVertices k ≤ maxVertices K := Nat.mul_le_mul_left 3 ha
  have hA := Nat.pow_le_pow_left ha 3
  have ht := tablePrice_mono hv hA (by omega : 7*k+3 ≤ 7*K+3)
  have he := bitEdgesCharge_mono hw hk
  have hm := Nat.mul_le_mul_left 16 (Nat.add_le_add_right hA 1)
  have hp := Nat.mul_le_mul_left 8 (matchingBitCharge_mono hk)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add he ht) hm) hp

def sourceMatchingCap (q a r n T : ℕ) :=
  let U := signedSourceCap q a r n T
  compileWordCharge q a r n T+bitMatchingRowsCharge U U

theorem compileBudgetRows_cost (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) :
    (compileBudgetRows P zero one input T).visits ≤ sourceMatchingCap q a P.instructions.length input.length T := by
  let out := (compileWordClauses P zero one input T).value
  let U := signedSourceCap q a P.instructions.length input.length T
  have H := signedSourceInput_bounds P zero one input T
  have hk : out.clauses.length ≤ U := by have hh : out.arity+out.clauses.length+8 ≤ U := H.1; omega
  have hcost := bitMatchingRows_cost out.clauses (W:=U) H.2
  exact Nat.add_le_add (compileWordClauses_visits P zero one input T)
    (hcost.trans (bitMatchingRowsCharge_mono (le_refl U) hk))

def compileAndVerifyBudget (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) (full : Bool) (cert : List Bool) : Bool × ℕ :=
  let run := compileBudgetRows P zero one input T
  let verify := BudgetVerify.runRow full run.value cert
  (verify.1,run.visits+verify.2)

theorem compileAndVerifyBudget_exact (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) :
    let out := (compileBudgetRows P zero one input T).value
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ cert, cert.length ≤ BudgetVerify.cap out.length ∧
        (compileAndVerifyBudget P zero one input T full cert).1 = true := by
  simp only [compileAndVerifyBudget]
  exact compileBudgetRows_verified P zero one input T full

theorem compileBudgetRows_output_length (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileBudgetRows P zero one input T).value.length ≤
      compiledBitCharge q a P.instructions.length input.length T :=
  (compileMatching_output_le P zero one input T (compileBudgetRows_value P zero one input T).symm).trans
    (compileBitMatching_cost P zero one input T)

def sourceMembershipCap (q a r n T : ℕ) :=
  let M := compiledBitCharge q a r n T
  sourceMatchingCap q a r n T+BudgetVerify.totalCharge M (BudgetVerify.cap M)

theorem compileAndVerifyBudget_cost (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) (cert : List Bool)
    (h : cert.length ≤ BudgetVerify.cap (compileBudgetRows P zero one input T).value.length) :
    (compileAndVerifyBudget P zero one input T full cert).2 ≤
      sourceMembershipCap q a P.instructions.length input.length T := by
  let hM := compileBudgetRows_output_length P zero one input T
  exact Nat.add_le_add (compileBudgetRows_cost P zero one input T)
    ((BudgetVerify.runRow_time full _ cert).trans (verifier_charge_mono hM (h.trans (cap_mono hM))))

end Grid.BudgetRun
