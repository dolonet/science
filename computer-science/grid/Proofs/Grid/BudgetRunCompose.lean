import Grid.BudgetRunBounds

/-! Composition through the printed row and the verifier's actual charged
scan. Witness length is bounded by the serialized row length. -/
namespace Grid.BudgetRun
open Pipeline Binary Complexity.CookTableau MatchCost

theorem solveBitTable_output_le (cs : List RawClause) :
    (printBitTable (solveBitTable cs).1).length ≤ (solveBitTable cs).2 := by
  unfold solveBitTable
  dsimp only
  rw [printBitTable_value,printInstance_length]
  unfold printCharge
  omega

theorem runBitMatching_output_le {bits out : List Bool} (h : (runBitMatching bits).1 = some out) :
    out.length ≤ (runBitMatching bits).2 := by
  unfold runBitMatching at h ⊢
  cases hb : parseMatchingWords bits with
  | none => simp [hb] at h
  | some cs =>
    rw [hb] at h
    have ho : printBitTable (solveBitTable cs).1 = out := Option.some.inj h
    rw [← ho]
    exact (solveBitTable_output_le cs).trans (Nat.le_add_left _ _)

theorem compileMatching_output_le (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) {out : List Bool} (h : (compileBitMatching P zero one input T).value = some out) :
    out.length ≤ (compileBitMatching P zero one input T).visits := by
  simp only [compileBitMatching] at h ⊢
  exact (runBitMatching_output_le (bits := (compileMatchingInput P zero one input T).value) h).trans
    (Nat.le_add_left _ _)

theorem compileMatching_has_output (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    ∃ out, (compileBitMatching P zero one input T).value = some out := by
  rw [compileBitMatching_value,scanPipeline_value,(printed_stream _).1]
  exact ⟨_,rfl⟩

theorem cap_mono {n N : ℕ} (h : n ≤ N) : BudgetVerify.cap n ≤ BudgetVerify.cap N := by
  unfold BudgetVerify.cap
  gcongr

theorem verifier_charge_mono {M N L K : ℕ} (hM : M ≤ N) (hL : L ≤ K) :
    BudgetVerify.totalCharge M L ≤ BudgetVerify.totalCharge N K := by
  open Verifier Verifier.Loop in
  unfold BudgetVerify.totalCharge BudgetVerify.parseCharge work ruleWork hitWork doubleFold Gate.foldSize
  dsimp only
  gcongr

def matchingMemberCharge (q a r n T : ℕ) :=
  let M := compiledBitCharge q a r n T
  M+BudgetVerify.totalCharge M (BudgetVerify.cap M)

theorem matchingMemberCharge_polynomial (q a r : ℕ) :
    HasBound (matchingMemberCharge q a r) := by
  have h := compiledBitCharge_polynomial q a r
  exact bound_add h (bound_verifier h (bound_cert_cap h))

def verifyMatchingSource (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) (full : Bool) (cert : List Bool) : Bool × ℕ :=
  let compiled := compileBitMatching P zero one input T
  match compiled.value with
  | none => (false,compiled.visits)
  | some out =>
    let checked := BudgetVerify.runRow full out cert
    (checked.1,compiled.visits+checked.2)

theorem verifyMatchingSource_cost (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) (cert out : List Bool)
    (ho : (compileBitMatching P zero one input T).value = some out)
    (hc : cert.length ≤ BudgetVerify.cap out.length) :
    (verifyMatchingSource P zero one input T full cert).2 ≤
      matchingMemberCharge q a P.instructions.length input.length T := by
  let M := compiledBitCharge q a P.instructions.length input.length T
  have h := compileBitMatching_cost P zero one input T
  have hm : out.length ≤ M := (compileMatching_output_le P zero one input T ho).trans h
  have hv := (BudgetVerify.runRow_time full out cert).trans (verifier_charge_mono hm (hc.trans (cap_mono hm)))
  unfold verifyMatchingSource matchingMemberCharge
  simp only [ho]
  exact Nat.add_le_add h hv

theorem verifyMatchingSource_exact (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) (full : Bool) (out : List Bool)
    (ho : (compileBitMatching P zero one input T).value = some out) :
    (∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
      ∃ cert, cert.length ≤ BudgetVerify.cap out.length ∧
        (verifyMatchingSource P zero one input T full cert).1 = true := by
  rw [compileBitMatching_verified P zero one input T full]
  simp only [verifyMatchingSource,ho,Option.some.injEq]
  constructor
  · rintro ⟨out',cert,rfl,hc,hv⟩
    exact ⟨cert,hc,hv⟩
  · rintro ⟨cert,hc,hv⟩
    exact ⟨out,cert,rfl,hc,hv⟩

theorem matchingSource_to_budget (P : ListedMachine q a) (zero one : Fin a) :
    ∃ K d : ℕ, ∀ input T, ∃ out : List Bool,
      (compileBitMatching P zero one input T).value = some out ∧
      (compileBitMatching P zero one input T).visits ≤ K*(input.length+T+1)^d ∧
      Pipeline.readOutput out = some ((ThreeMatching.generatedRow (Pipeline.parsed (emit P zero one input T))).1,
        ThreeMatching.generatedRowBits (Pipeline.parsed (emit P zero one input T)),
        (ThreeMatching.generatedRow (Pipeline.parsed (emit P zero one input T))).2.2) ∧
      ∀ full,
        ((∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s) ↔
          ∃ cert, cert.length ≤ BudgetVerify.cap out.length ∧
            (verifyMatchingSource P zero one input T full cert).1 = true) ∧
        ∀ cert, cert.length ≤ BudgetVerify.cap out.length →
          (verifyMatchingSource P zero one input T full cert).2 ≤ K*(input.length+T+1)^d := by
  obtain ⟨K,d,h⟩ := matchingMemberCharge_polynomial q a P.instructions.length
  refine ⟨K,d,fun input T => ?_⟩
  obtain ⟨out,ho⟩ := compileMatching_has_output P zero one input T
  refine ⟨out,ho,?_,?_,fun full => ⟨verifyMatchingSource_exact P zero one input T full out ho,?_⟩⟩
  · refine (compileBitMatching_cost P zero one input T).trans ?_
    exact (Nat.le_add_right ..).trans (h input.length T)
  · have hd := scanPipeline_decoded P zero one input T
    rw [← compileBitMatching_value P zero one input T,ho] at hd
    exact hd
  · intro cert hc
    exact (verifyMatchingSource_cost P zero one input T full cert out ho hc).trans (h input.length T)

end Grid.BudgetRun
