import PrimeConclusion

namespace Andreev.Network

open DG285.Grid DG285.Plane DG29.NW Andreev.Projection

/-- The placement at the Johnson cutoff also works for an eventually larger
cap, provided the cap remains at most one third of the prime order. -/
theorem range_placement_quartic (k : ℕ → ℕ) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3) :
    ∃ A : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] {n : ℕ} (H : Graph V E (Fin n))
      (p : ℕ) [Fact p.Prime],
      A * (Fintype.card V + Fintype.card E + 1)^4 ≤ p → Placed H p (k p) := by
  obtain ⟨A, hA⟩ := johnson_placement_quartic
  refine ⟨max A N, ?_⟩
  intro V E v e n H p prime hp
  have hthreshold : A * (Fintype.card V + Fintype.card E + 1)^4 ≤ p :=
    (Nat.mul_le_mul_right _ (le_max_left A N)).trans hp
  have hlarge : N ≤ p :=
    (le_max_right A N).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)).trans hp)
  obtain ⟨lower, upper⟩ := hN p hlarge
  obtain ⟨h5, _, Y, Z, T, fY, fZ, fT, x, left, right, copy, D, hD, hd, hn, hs⟩ :=
    hA H p hthreshold
  exact ⟨h5, upper, Y, Z, T, fY, fZ, fT, x, left, right, copy, D, hD,
    hd.trans lower, hn, hs⟩

theorem range_placement (k : ℕ → ℕ) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3) :
    UniformPlacement k := by
  obtain ⟨A, hA⟩ := range_placement_quartic k N hN
  exact ⟨A, 4, @hA⟩

/-- Formula VNP membership and a nonuniform HC projection over successive primes. -/
theorem prime_NW_HC_range (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ q ≥ 2, k q < q) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3) :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R k) ∧
    PProjection (PrimeNW R k) (HC R) :=
  ⟨prime_vnp R (fun j => k (primeAt j)) (fun j => hk _ (primeFact j).out.two_le),
    prime_HC_of_readable_representation R
      (prime_readable_of_lists (prime_lists_of_placement (range_placement k N hN)))⟩

/-- Formula VNP membership and a nonuniform HC projection over powers of one prime. -/
theorem ext_NW_HC_range (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (hk : ∀ q ≥ 2, k q < q) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3) :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R k) ∧
    PProjection (ExtNW p R k) (HC R) :=
  fixed_result p R k hk N (fun q hq => by
    obtain ⟨lower, upper⟩ := hN q hq
    exact ⟨lower, by omega⟩)

theorem prime_transfer_HC_range {R : Type} [Field R] (k : ℕ → ℕ)
    (hk : ∀ q ≥ 2, k q < q) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3)
    {A : ℕ → Type} {f : ∀ i, MvPolynomial (A i) R} (h : PProjection (HC R) f) :
    PProjection (PrimeNW R k) f :=
  (prime_NW_HC_range R k hk N hN).2.trans h

theorem ext_transfer_HC_range (p : ℕ) [Fact p.Prime] {R : Type} [Field R] (k : ℕ → ℕ)
    (hk : ∀ q ≥ 2, k q < q) (N : ℕ)
    (hN : ∀ q ≥ N, johnson q ≤ k q ∧ k q ≤ q / 3)
    {A : ℕ → Type} {f : ∀ i, MvPolynomial (A i) R} (h : PProjection (HC R) f) :
    PProjection (ExtNW p R k) f :=
  (ext_NW_HC_range p R k hk N hN).2.trans h

#print axioms range_placement_quartic
#print axioms range_placement
#print axioms prime_NW_HC_range
#print axioms ext_NW_HC_range
#print axioms prime_transfer_HC_range
#print axioms ext_transfer_HC_range

end Andreev.Network
