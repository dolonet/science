import ModularXor

namespace Andreev.Paper

open DG285.Plane Andreev.Modular

/-- Uniform size lower bound for all finite fields and all eligible caps.
The gate modulus is independent of the characteristic of the indexing field. -/
def ModularLower (d ℓ : ℕ) (Eligible : ℕ → ℕ → Prop) (η : ℝ) (N : ℕ) : Prop :=
  ∀ {K G : Type} [Field K] [Fintype K] [Fintype G] {k : ℕ} (c : Net ℓ (K × K) G),
    let q := Fintype.card K
    N ≤ q → Eligible q k → c.depth ≤ d → c.Computes (ExistsGraph K k) →
      Real.exp ((q : ℝ)^η) ≤ Fintype.card G

/-- The arbitrary prime-modulus bound and the two promised XOR cases.
The XOR exponent and threshold are common to its two degree caps. -/
theorem corollary3 (d : ℕ) :
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (θ : ℝ), 0 < θ → θ < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ModularLower d ℓ
        (fun q k => (q : ℝ)^θ ≤ min ((k : ℝ) + 1) ((q : ℝ) - k)) η N) ∧
    (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ModularLower d 2
      (fun q k => k = johnson q ∨ k = ⌊(q : ℝ) / Real.logb 2 q⌋₊) η N) :=
  ⟨fun ℓ _ _ pos _ => modular_bound ℓ d pos, xor_bound d⟩

#print axioms Andreev.Paper.corollary3

end Andreev.Paper
