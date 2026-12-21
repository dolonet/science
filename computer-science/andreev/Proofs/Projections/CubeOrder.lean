import NonnegativeCost
import CubePower

namespace Andreev.Cuts

open Andreev.Bit DG29.NW

/-- At the ceiling cube-root gap the exponent of the least order is three. -/
theorem cube_order (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q : ℕ → ℕ} (card : ∀ i, Fintype.card (K i) = q i) (dense : DenseOrders q) :
    ∃ Q, LeastCosts K q cubeCap Q ∧ PowerScale Q 3 := by
  have below (i : ℕ) : cubeCap (q i) < q i := by
    apply cubeCap_below
    rw [← card]
    exact Fintype.card_pos
  have h := nonnegative_cost K card (by norm_num : (0 : ℝ) < 1/3)
    (by norm_num) dense (cube_power q) below
  norm_num at h
  exact h

theorem cube_primes :
    ∃ Q, LeastCosts DG29.NW.primeIndex primeAt cubeCap Q ∧ PowerScale Q 3 :=
  cube_order _ (fun _ => ZMod.card _) primes_dense

theorem cube_powers (p : ℕ) [Fact p.Prime] :
    ∃ Q, LeastCosts (extIndex p) (fun i => p ^ Nat.clog p (i+3)) cubeCap Q ∧ PowerScale Q 3 :=
  cube_order _ (extIndex_card p) (powers_dense p)

#print axioms cube_order
#print axioms cube_primes
#print axioms cube_powers

end Andreev.Cuts
