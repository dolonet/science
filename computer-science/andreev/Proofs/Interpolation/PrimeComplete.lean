import PrimePlan
import PlanReduction
import NearPrime

namespace Andreev.Bit

theorem near_primes_complete (nz : Bool) {ε : ℝ} (pos : 0 < ε) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q : ℕ, q.Prime → k q < q) (B : ℕ)
    (gap : ∀ q : ℕ, q.Prime → B ≤ q →
      (q : ℝ)^ε ≤ k q ∧ (k q : ℝ) ≤ q - (q : ℝ)^(1/2+ε)) :
    DecisionComplete (matrixExists .primes nz k) ∧
      CountingComplete (matrixCount .primes nz k) := by
  obtain ⟨N,C,d,hd,large⟩ := near_prime pos k B gap
  obtain ⟨a, solve⟩ := prime_plan cap range N C d hd large
  have red := solve.reduction nz
  obtain ⟨decide, count⟩ := primes_membership nz cap range
  exact ⟨red.decision decide, red.counting count⟩

#print axioms near_primes_complete

end Andreev.Bit
