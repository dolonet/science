import DegreeWindow
import ProjectionRange

namespace Andreev.Network

open DG29.NW Andreev.Projection

/-- Formula VNP membership and nonuniform HC projections through a degree window
over successive primes. -/
theorem prime_NW_HC_window (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (primeAt j) < primeAt j) (window : DegreeWindow primeAt k) :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R k) ∧
    PProjection (PrimeNW R k) (HC R) := by
  refine ⟨prime_vnp R (fun j => k (primeAt j)) hk, ?_⟩
  have index_le_order (j : ℕ) : j ≤ primeAt j := by
    have h : j + 1 ≤ primeAt j :=
      Nat.le_nth (fun hf => False.elim (Nat.infinite_setOf_prime hf))
    exact Nat.le_of_succ_le h
  obtain ⟨C, d, indices⟩ := window_indices index_le_order window
  refine ⟨C, d, fun i => ?_⟩
  obtain ⟨j, hj, room⟩ := indices i
  refine ⟨j, hj, cycle_room R (primeIndex j) i (k (primeAt j)) ?_ ?_⟩
  · simpa only [ZMod.card] using hk j
  · simpa only [ZMod.card] using room

theorem prime_transfer_HC_window {R : Type} [Field R] (k : ℕ → ℕ)
    (hk : ∀ j, k (primeAt j) < primeAt j) (window : DegreeWindow primeAt k)
    {A : ℕ → Type} {f : ∀ i, MvPolynomial (A i) R} (h : PProjection (HC R) f) :
    PProjection (PrimeNW R k) f :=
  (prime_NW_HC_window R k hk window).2.trans h

end Andreev.Network

#print axioms Andreev.Network.prime_NW_HC_window
#print axioms Andreev.Network.prime_transfer_HC_window
