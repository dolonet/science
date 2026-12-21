import FieldPlacement
import JohnsonRoom

namespace Andreev.Network

open Andreev.Routing DG285 DG285.Plane DG285.Grid DG29.NW Andreev.Projection

/-- Uniform placement at the exact integer Johnson cutoff. -/
theorem johnson_placement_quartic :
    ∃ A : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] {n : ℕ} (H : Graph V E (Fin n))
      (p : ℕ) [Fact p.Prime],
      A * (Fintype.card V + Fintype.card E + 1)^4 ≤ p → Placed H p (johnson p) := by
  obtain ⟨A, hA⟩ := johnson_room
  refine ⟨A, ?_⟩
  intro V E v e n H p prime hp
  obtain ⟨L, hl, hlen, hq, hk, upper⟩ := hA _ _ hp
  obtain ⟨h5,Y,Z,T,fY,fZ,fT,x,left,right,M,hpos,_,hd,hs⟩ :=
    field_placement H (ZMod p) hl (by rwa [ZMod.card]) (by rwa [ZMod.card]) hk
  rw [ZMod.card] at h5 hs
  exact ⟨h5,upper,Y,Z,T,fY,fZ,fT,x,left,right,M,6 * Fintype.card T,
    by omega,hd,by omega,hs⟩

theorem johnson_placement : UniformPlacement johnson := by
  obtain ⟨A,h⟩ := johnson_placement_quartic
  exact ⟨A,4,@h⟩

/-- Every prime above a single polynomial threshold works for every input circuit. -/
theorem every_large_prime :
    ∃ A : ℕ, ∀ {s n : ℕ} (c : Circuit n s) (p : ℕ) [Fact p.Prime],
      A * (s + 1)^4 ≤ p → Nonempty (CircuitListWitness (ZMod p) c (johnson p)) := by
  obtain ⟨A, h⟩ := johnson_placement_quartic
  refine ⟨A * 2021^4, ?_⟩
  intro s n c p prime hp
  obtain ⟨V, E, v, e, H, size, models⟩ := circuit_graph c
  apply witness_of_graph H c models
  apply Placed.represented
  apply h
  rw [mul_assoc, ← mul_pow] at hp
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans hp

theorem consecutive_prime_lists : PrimeListRepresentation johnson :=
  prime_lists_of_placement johnson_placement

/-- The nonuniform projection and the membership certificate use the same
successive primes, the same full set of rows and the same strict cutoff. -/
theorem prime_NW_HC (R : Type) [Field R] :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R johnson) ∧
    PProjection (PrimeNW R johnson) (HC R) :=
  ⟨(prime_lists_at_johnson R).1, (prime_lists_at_johnson R).2 consecutive_prime_lists⟩

theorem prime_transfer_HC {R : Type} [Field R] {A : ℕ → Type}
    {f : ∀ i, MvPolynomial (A i) R} (h : PProjection (HC R) f) :
    PProjection (PrimeNW R johnson) f := (prime_NW_HC R).2.trans h

#print axioms prime_transfer_HC
#print axioms johnson_placement_quartic
#print axioms johnson_placement
#print axioms every_large_prime
#print axioms consecutive_prime_lists
#print axioms prime_NW_HC

end Andreev.Network
