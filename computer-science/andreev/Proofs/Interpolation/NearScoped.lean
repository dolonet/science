import CapExtension
import ScopeCap
import NearCompleteness
import PrimeComplete

namespace Andreev.Bit

/-- Only powers with a positive exponent are inputs to the cap algorithm. -/
theorem near_powers_scoped (p : ℕ) [hp : Fact p.Prime] (nz : Bool)
    {θ : ℝ} (pos : 0 < θ) {k : ℕ → ℕ}
    (cap : WordTime (fun h : {h : ℕ // 0 < h} => marks (p^h.val))
      (fun h => marks (k (p^h.val))))
    (range : ∀ h : ℕ, 0 < h → k (p^h) < p^h) (B : ℕ)
    (gap : ∀ h : ℕ, 0 < h → B ≤ p^h →
      ((p^h : ℕ) : ℝ)^θ ≤ min ((k (p^h) : ℝ)+1) (((p^h : ℕ) : ℝ)-k (p^h))) :
    DecisionComplete (matrixExists (.powers p) nz k) ∧
      CountingComplete (matrixCount (.powers p) nz k) := by
  obtain ⟨l, time, eq⟩ := powers_extension p cap
  have good (h : ℕ) (posh : 0 < h) : l (p^h) < p^h := by
    rw [← eq h posh]
    exact range h posh
  have same := cap_at_powers p nz eq
  have main := near_complete p nz pos time good (B+2) (by
    intro h bound
    have posh : 0 < h := by
      by_contra! hz
      rw [show h = 0 by omega, pow_zero] at bound
      omega
    rw [← eq h posh]
    exact gap h posh (by omega))
  unfold matrixExists matrixCount at main ⊢
  rw [same]
  exact main

/-- The running time of the cap is needed only at primes. -/
theorem near_primes_scoped (nz : Bool) {ε : ℝ} (pos : 0 < ε) {k : ℕ → ℕ}
    (cap : WordTime (fun q : {q : ℕ // q.Prime} => marks q.val) (fun q => marks (k q.val)))
    (range : ∀ q : ℕ, q.Prime → k q < q) (B : ℕ)
    (gap : ∀ q : ℕ, q.Prime → B ≤ q →
      (q : ℝ)^ε ≤ k q ∧ (k q : ℝ) ≤ q - (q : ℝ)^(1/2+ε)) :
    DecisionComplete (matrixExists .primes nz k) ∧
      CountingComplete (matrixCount .primes nz k) := by
  obtain ⟨l, time, eq⟩ := primes_extension cap
  have good (q : ℕ) (prime : q.Prime) : l q < q := by
    rw [← eq q prime]
    exact range q prime
  have same := cap_at_primes nz eq
  have main := near_primes_complete nz pos time good B (by
    intro q prime bound
    rw [← eq q prime]
    exact gap q prime bound)
  unfold matrixExists matrixCount at main ⊢
  rw [same]
  exact main

#print axioms near_powers_scoped
#print axioms near_primes_scoped

end Andreev.Bit
