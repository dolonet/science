import VNPWindow
import OrderWindows
import JohnsonGap
import SmallOrders

namespace Andreev.VNP

open DG29.NW DG285.Plane Andreev.Network

theorem eventual_gap (k : ℕ → ℕ) {B : ℕ}
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q/3) :
    ∃ M : ℕ, ∀ q ≥ M, (q : ℝ)^((1 : ℝ)/3) ≤ min ((k q : ℝ)+1) ((q : ℝ)-k q) := by
  obtain ⟨N,hn⟩ := johnson_gap
  refine ⟨max B N, fun q hq => ?_⟩
  obtain ⟨hb,hm⟩ := max_le_iff.mp hq
  exact hn q _ hm (hk q hb).1 (hk q hb).2

theorem prime_range (R : Type) [Field R] (k : ℕ → ℕ)
    (below : ∀ j, k (primeAt j) < primeAt j) {B : ℕ}
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q/3) :
    Complete (PrimeNW R k) := by
  obtain ⟨M, gap⟩ := eventual_gap k hk
  exact prime_complete R k below
    (prime_orders (θ := (1:ℝ)/3) (by norm_num) (by norm_num) k M gap)

theorem power_range (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (below : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j)) {B : ℕ}
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q/3) :
    Complete (ExtNW p R k) := by
  obtain ⟨M, gap⟩ := eventual_gap k hk
  exact extension_complete p R k below
    (power_orders p (θ := (1:ℝ)/3) (by norm_num) (by norm_num) k M gap)

theorem prime_johnson (R : Type) [Field R] : Complete (PrimeNW R johnson) :=
  prime_range R johnson (fun j => cutoff_lt (primeFact j).out.two_le) johnson_range

theorem power_johnson (p : ℕ) [Fact p.Prime] (R : Type) [Field R] :
    Complete (ExtNW p R johnson) :=
  power_range p R johnson (fun j => cutoff_lt (by
    have := (power_bound p j).1
    omega)) johnson_range

#print axioms eventual_gap
#print axioms prime_range
#print axioms power_range
#print axioms prime_johnson
#print axioms power_johnson

end Andreev.VNP
