import BlockVerifier
import BlockCountBound

namespace Andreev.Cuts

noncomputable def cutMargin (q k : ℕ) :=
  min ((k : ℝ)+1) ((q-k : ℕ) : ℝ) * Real.logb 2 q

/-- The order bound and the cut bound hold for the same verifier. -/
theorem verifier_limit :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → ∀ (K : Type) [Field K] [Fintype K] (k : ℕ),
      k < Fintype.card K → RealizesAll K k (D*n) →
      6*n ≤ Fintype.card K ∧ 2*(n : ℝ) ≤ cutMargin (Fintype.card K) k := by
  obtain ⟨C,hC,compile⟩ := block_verifier
  refine ⟨C*6,by omega,?_⟩
  intro n hn K _ _ k hk all
  obtain ⟨b,first,limit⟩ := hard_blocks n hn
  obtain ⟨a,m,c,e,size,checks⟩ := compile (6*n) (by omega) b first
  rw [← mul_assoc] at size
  have inj := block_injective b first
  have proj := select_word c e _ inj checks (all c size)
  refine ⟨?_, limit K k hk proj⟩
  obtain ⟨u,_,eq⟩ := proj
  simpa only [Fintype.card_fin] using row_limit _ inj u eq (fun _ => false)

/-- Rounding the circuit budget down only changes the absolute constant. -/
theorem verifier_necessary :
    ∃ D : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s → ∀ (K : Type) [Field K] [Fintype K] (k : ℕ),
      k < Fintype.card K → RealizesAll K k s →
      s ≤ D * Fintype.card K ∧ (s : ℝ) ≤ D * cutMargin (Fintype.card K) k := by
  obtain ⟨D,pos,bound⟩ := verifier_limit
  refine ⟨D,pos,?_⟩
  intro s big K _ _ k hk all
  let n := s / D
  have enough : D*n ≤ s := Nat.mul_div_le s D
  have hn : 0 < n := Nat.div_pos big pos
  obtain ⟨ord,cap⟩ := bound n hn K k hk (all.smaller enough)
  have size : s ≤ D*(2*n) := by
    have div : s % D + D*n = s := Nat.mod_add_div s D
    have rem := Nat.mod_lt s pos
    have step : D ≤ D*n := Nat.le_mul_of_pos_right _ hn
    rw [show 2*n = n+n by omega,mul_add]
    omega
  refine ⟨size.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  have scaled : (s : ℝ) ≤ D * (2*(n : ℝ)) := by exact_mod_cast size
  exact scaled.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))

#print axioms verifier_limit
#print axioms verifier_necessary

end Andreev.Cuts
