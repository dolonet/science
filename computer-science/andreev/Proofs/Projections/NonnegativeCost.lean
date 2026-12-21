import LeastOrder
import NecessaryPower
import SufficientPower

namespace Andreev.Cuts

open DG29.NW

/-- The nonnegative projection cost for any sequence of fields with bounded
multiplicative gaps between available orders. No uniformity of the cap is needed. -/
theorem nonnegative_cost (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q k : ℕ → ℕ} (card : ∀ i, Fintype.card (K i) = q i)
    {α : ℝ} (pos : 0 < α) (half : α ≤ 1/2) (dense : DenseOrders q)
    (law : PowerGap q k α) (hk : ∀ i, k (q i) < q i) :
    ∃ Q, LeastCosts K q k Q ∧ PowerScale Q (1/α) := by
  have feasible : ∀ s, ∃ i, RealizesAll (K i) (k (q i)) s := by
    obtain ⟨S,upper⟩ := sufficient_power pos half dense law hk 1 zero_lt_one
    intro s
    obtain ⟨i,_,all⟩ := upper (max S s) (le_max_left _ _)
    exact ⟨i,RealizesAll.smaller (all _ (card i)) (le_max_right S s)⟩
  obtain ⟨Q,least⟩ := (least_costs_iff K q k).mpr feasible
  refine ⟨Q,least,?_⟩
  intro ε he
  obtain ⟨A,lower⟩ := necessary_power pos law hk ε he
  obtain ⟨B,upper⟩ := sufficient_power pos half dense law hk ε he
  refine ⟨max A B,fun s hs => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hs
  constructor
  · obtain ⟨i,eq,ok⟩ := (least s).1
    rw [eq]
    exact lower s a i _ (card i) ok
  · obtain ⟨i,cost,ok⟩ := upper s b
    have le := (least s).2 _ ⟨i,rfl,ok _ (card i)⟩
    exact (Nat.cast_le.mpr le).trans cost

theorem nonnegative_primes {k : ℕ → ℕ} {α : ℝ}
    (pos : 0 < α) (half : α ≤ 1/2) (law : PowerGap primeAt k α)
    (hk : ∀ i, k (primeAt i) < primeAt i) :
    ∃ Q, LeastCosts primeIndex primeAt k Q ∧ PowerScale Q (1/α) :=
  nonnegative_cost primeIndex (fun _ => ZMod.card _) pos half primes_dense law hk

theorem nonnegative_powers (p : ℕ) [Fact p.Prime] {k : ℕ → ℕ} {α : ℝ}
    (pos : 0 < α) (half : α ≤ 1/2)
    (law : PowerGap (fun i => p ^ Nat.clog p (i+3)) k α)
    (hk : ∀ i, k (p ^ Nat.clog p (i+3)) < p ^ Nat.clog p (i+3)) :
    ∃ Q, LeastCosts (extIndex p) (fun i => p ^ Nat.clog p (i+3)) k Q ∧ PowerScale Q (1/α) :=
  nonnegative_cost (extIndex p) (extIndex_card p) pos half (powers_dense p) law hk

#print axioms nonnegative_cost
#print axioms nonnegative_primes
#print axioms nonnegative_powers

end Andreev.Cuts
