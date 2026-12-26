import Grid.BudgetRunEdgeResult

/-! A uniform monomial bound from input length and prescribed time,
covering the binary edge producer and the serialized verifier. -/
namespace Grid.BudgetRun
open MatchCost Pipeline Binary Complexity.CookTableau

private theorem edgeMetadata_bound {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => edgeMetadataCharge (f n T) (g n T)) := by
  have K := bound_mul (bound_const 3) hg
  have hC := bound_add (bound_mul K (bound_add (bound_add
    (bound_mul K (bound_add (bound_mul (bound_const 44) hf) (bound_const 7)))
    (bound_mul K (bound_add (bound_mul (bound_const 22) hf) (bound_const 5)))) (bound_const 6))) (bound_const 1)
  have hc := bound_mul (bound_const 2) (bound_add (bound_mul K
    (bound_add (bound_mul (bound_const 30) hg) (bound_const 4))) (bound_const 1))
  have hp := bound_mul (bound_const 64) (bound_pow 2 (bound_add (bound_add K (bound_const 1)) (bound_const 1)))
  exact bound_add (bound_add (bound_add (bound_add hC hc) hp)
    (bound_mul (bound_const 40) hg)) (bound_const 20)

private theorem edgeTrial_bound {u m k : ℕ → ℕ → ℕ} (hu : HasBound u) (hm : HasBound m) (hk : HasBound k) :
    HasBound (fun n T => trialEdgeCharge (u n T) (m n T) (k n T)) := by
  have h₄₄ := bound_mul (bound_const 44) hu
  have h₂ := bound_mul (bound_const 2) hu
  have hport := bound_add (bound_add (bound_add (bound_add
    (bound_mul hu (bound_add h₄₄ (bound_const 6))) h₂) (bound_const 3))
    (bound_mul hm (bound_add h₄₄ (bound_const 25)))) (bound_const 3)
  have hside := bound_add (bound_add hport h₄₄) (bound_const 6)
  have ha := bound_add (bound_add
    (bound_mul hk (bound_add (bound_mul (bound_const 44) h₂) (bound_const 25)))
    (bound_mul (bound_const 300) h₂)) (bound_const 70)
  exact bound_add (bound_add (bound_add (bound_mul (bound_const 2) hside) hport) ha) (bound_const 7)

private theorem bound_each {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => Scan.eachCharge (f n T) (g n T)) :=
  bound_add (bound_mul hf (bound_add (bound_mul (bound_const 3) hg) (bound_const 3))) (bound_const 2)

private theorem edges_bound : HasBound (fun n _ => bitEdgesCharge n n) := by
  have hn := bound_first
  have hA := bound_maxSide
  have hm := edgeMetadata_bound hn hn
  have hu := bound_add (bound_add (bound_add hn hA) (bound_mul (bound_const 7) hn)) (bound_const 3)
  have ht := edgeTrial_bound hu (bound_mul (bound_const 3) hn) hn
  have hc := bound_mul (bound_const 3)
    (bound_add (bound_mul hA (bound_add (bound_mul (bound_const 10) hA) (bound_const 4))) (bound_const 1))
  have h₁ := bound_mul (bound_add (bound_add ht hc) (bound_const 5)) (bound_pow 3 hA)
  have h₂ := bound_each hA (bound_each hA (bound_each hA (bound_const 4)))
  exact bound_add (bound_add (bound_add (bound_add hm h₁) (bound_const 1)) h₂) (bound_const 1)

private theorem rows_bound : HasBound (fun n _ => bitMatchingRowsCharge n n) := by
  have he := edges_bound
  have hA := bound_pow 3 bound_maxSide
  have ht := bound_bitTable bound_maxVertices hA
    (bound_add (bound_mul (bound_const 7) bound_first) (bound_const 3))
  have hi := bound_mul (bound_const 16) (bound_add hA (bound_const 1))
  have hp := bound_mul (bound_const 8) matching_bit_charge_bound
  exact bound_add (bound_add (bound_add he ht) hi) hp

theorem sourceMatchingCap_polynomial (q a r : ℕ) : HasBound (sourceMatchingCap q a r) := by
  have ha : HasBound (signedSourceCap q a r) :=
    bound_of_le (signed_cap_le_charge q a r) (signedPackedSourceCharge_polynomial q a r)
  have hw : HasBound (compileWordCharge q a r) :=
    bound_of_le (compile_word_le_charge q a r) (signedPackedSourceCharge_polynomial q a r)
  exact bound_add hw (bound_comp (f := fun x => bitMatchingRowsCharge x x) (g := signedSourceCap q a r) rows_bound ha)

theorem sourceMembershipCap_polynomial (q a r : ℕ) : HasBound (sourceMembershipCap q a r) := by
  have H := compiledBitCharge_polynomial q a r
  exact bound_add (sourceMatchingCap_polynomial q a r) (bound_verifier H (bound_cert_cap H))

theorem bitMatchingSource_polynomial (P : ListedMachine q a) (zero one : Fin a) :
    ∃ K d : ℕ, ∀ input T,
      (compileBudgetRows P zero one input T).visits ≤ K*(input.length+T+1)^d ∧
        ∀ full cert, cert.length ≤ BudgetVerify.cap (compileBudgetRows P zero one input T).value.length →
          (compileAndVerifyBudget P zero one input T full cert).2 ≤ K*(input.length+T+1)^d := by
  obtain ⟨K,d,h⟩ := sourceMembershipCap_polynomial q a P.instructions.length
  refine ⟨K,d,fun input T => ⟨?_,?_⟩⟩
  · exact (compileBudgetRows_cost P zero one input T).trans ((Nat.le_add_right ..).trans (h input.length T))
  · intro full cert hc
    exact (compileAndVerifyBudget_cost P zero one input T full cert hc).trans (h input.length T)

end Grid.BudgetRun
