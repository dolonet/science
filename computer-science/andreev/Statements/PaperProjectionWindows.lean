import ScopedVNP
import RealThresholds
import SquareWindow

namespace Andreev.Paper

open DG29.NW DG285.Plane Andreev.Cuts Andreev.Network Andreev.VNP

/-- Prime orders, with index zero corresponding to the prime 3. -/
noncomputable abbrev primeOrders : ℕ → ℕ := primeAt

/-- At index j, this is the least power of p at least j + 3. -/
abbrev powerOrders (p : ℕ) (j : ℕ) : ℕ := p ^ Nat.clog p (j + 3)

def BoundedCaps (q k : ℕ → ℕ) : Prop := ∀ j, k (q j) < q j

def JohnsonCaps (q k : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ j, N ≤ q j → johnson (q j) ≤ k (q j) ∧ k (q j) ≤ q j / 3

private theorem powers_bounded (p : ℕ) [Fact p.Prime] {k : ℕ → ℕ}
    (h : BoundedCaps (powerOrders p) k) :
    BoundedCaps (fun j => Fintype.card (extIndex p j)) k := by
  intro j
  simpa only [extIndex_card] using h j

/-- VNP completeness for the Johnson range on the chosen sequence.
The cap is arbitrary outside that sequence and is allowed to be noncomputable. -/
theorem corollary2 (R : Type) [Field R] (k : ℕ → ℕ) :
    (BoundedCaps primeOrders k → JohnsonCaps primeOrders k → Complete (PrimeNW R k)) ∧
    (∀ (p : ℕ) [Fact p.Prime], BoundedCaps (powerOrders p) k →
      JohnsonCaps (powerOrders p) k → Complete (ExtNW p R k)) := by
  constructor
  · rintro hk ⟨N, hN⟩
    exact prime_scoped R k hk hN
  · rintro p inst hk ⟨N, hN⟩
    refine power_scoped p R k (powers_bounded p hk) (B := N) ?_
    intro j
    rw [extIndex_card]
    exact hN j

/-- Both indexed NW families are VNP-complete when every sufficiently
large real scale has a field order in the stated degree window. -/
theorem theorem5 (R : Type) [Field R] (k : ℕ → ℕ) :
    (BoundedCaps primeOrders k → RealWindows primeOrders k → Complete (PrimeNW R k)) ∧
    (∀ (p : ℕ) [Fact p.Prime], BoundedCaps (powerOrders p) k →
      RealWindows (powerOrders p) k → Complete (ExtNW p R k)) := by
  constructor
  · intro hk h
    exact prime_complete R k hk ((real_thresholds _ _).mp h)
  · intro p inst hk h
    have window := (real_thresholds _ _).mp h
    have card : (fun j => Fintype.card (extIndex p j)) = powerOrders p :=
      funext (extIndex_card p)
    exact extension_complete p R k (powers_bounded p hk) (card.symm ▸ window)

/-- It is enough to see the degree gap along the repeated squares of p. -/
theorem theorem5_repeated_squares (R : Type) [Field R] (k : ℕ → ℕ)
    (p : ℕ) [Fact p.Prime] (below : BoundedCaps (powerOrders p) k)
    {θ : ℝ} (pos : 0 < θ) (small : θ < 1) (N : ℕ)
    (gap : ∀ j : ℕ, N ≤ j → let q := p ^ (2^j : ℕ);
      (q : ℝ)^θ ≤ min ((k q : ℝ) + 1) ((q : ℝ) - k q)) :
    Complete (ExtNW p R k) :=
  extension_complete p R k (powers_bounded p below) (square_window p k pos small N gap)

#print axioms Andreev.Paper.corollary2
#print axioms Andreev.Paper.theorem5
#print axioms Andreev.Paper.theorem5_repeated_squares

end Andreev.Paper
