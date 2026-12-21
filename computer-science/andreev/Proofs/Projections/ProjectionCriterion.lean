import CycleWindow
import WindowVerifiers
import VerifierCycles
import OrderDensity

namespace Andreev.Cuts

open DG29.NW Andreev.Network

/-- No density or effectiveness of the order sequence is required. -/
theorem projection_criterion (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q k : ℕ → ℕ} (card : ∀ i, Fintype.card (K i) = q i)
    (hk : ∀ i, k (q i) < q i) :
    (DegreeWindow q k ↔ FrequentVerifiers K q k) ∧
    (FrequentVerifiers K q k ↔ FrequentCycles K q k) := by
  have a := window_verifiers K card hk
  have b := verifier_cycles K (q := q) (k := k)
  have c := cycle_window K card hk
  exact ⟨⟨a,c ∘ b⟩,⟨b,a ∘ c⟩⟩

theorem prime_criterion {k : ℕ → ℕ} (hk : ∀ i, k (primeAt i) < primeAt i) :
    (DegreeWindow primeAt k ↔ FrequentVerifiers primeIndex primeAt k) ∧
    (FrequentVerifiers primeIndex primeAt k ↔ FrequentCycles primeIndex primeAt k) :=
  projection_criterion primeIndex (fun _ => ZMod.card _) hk

theorem power_criterion (p : ℕ) [Fact p.Prime] {k : ℕ → ℕ}
    (hk : ∀ i, k (p ^ Nat.clog p (i+3)) < p ^ Nat.clog p (i+3)) :
    let q := fun i => p ^ Nat.clog p (i+3)
    (DegreeWindow q k ↔ FrequentVerifiers (extIndex p) q k) ∧
    (FrequentVerifiers (extIndex p) q k ↔ FrequentCycles (extIndex p) q k) :=
  projection_criterion (extIndex p) (extIndex_card p) hk

#print axioms projection_criterion
#print axioms prime_criterion
#print axioms power_criterion

end Andreev.Cuts
