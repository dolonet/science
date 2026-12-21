import PaperProjectionWindows
import CubeOrder
import SparseWindow

namespace Andreev.Paper

open DG29.NW Andreev.Bit Andreev.Cuts Andreev.Network

/-- Least common order for all weighted verifiers of a bounded size.
Each verifier may choose its own projection using nonnegative real constants. -/
theorem proposition2 (k : ℕ → ℕ) {α : ℝ} (pos : 0 < α) (half : α ≤ 1 / 2) :
    (BoundedCaps primeOrders k → PowerGap primeOrders k α →
      ∃ Q, LeastCosts primeIndex primeOrders k Q ∧ PowerScale Q (1 / α)) ∧
    (∀ (p : ℕ) [Fact p.Prime], BoundedCaps (powerOrders p) k →
      PowerGap (powerOrders p) k α →
      ∃ Q, LeastCosts (extIndex p) (powerOrders p) k Q ∧ PowerScale Q (1 / α)) := by
  constructor
  · intro hk gap
    obtain ⟨Q, least, scale⟩ := nonnegative_primes pos half gap hk
    exact ⟨Q, least, scale⟩
  · intro p inst hk gap
    exact nonnegative_powers p pos half gap hk

/-- At the ceiling cube-root gap the exponent of the least common order is three. -/
theorem proposition2_cube :
    (∃ Q, LeastCosts primeIndex primeOrders cubeCap Q ∧ PowerScale Q 3) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ Q, LeastCosts (extIndex p) (powerOrders p) cubeCap Q ∧ PowerScale Q 3) :=
  ⟨cube_primes, fun p _ => cube_powers p⟩

/-- The window criterion with real thresholds and any positive gap exponent. -/
def PositiveRealWindows (q k : ℕ → ℕ) : Prop :=
  ∃ A θ : ℝ, 1 < A ∧ 0 < θ ∧ ∃ N : ℝ, ∀ t : ℝ, N ≤ t →
    ∃ j : ℕ, t ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ t^A ∧
      (q j : ℝ)^θ ≤ min ((k (q j) : ℝ) + 1) ((q j : ℝ) - k (q j))

private theorem positive_real_windows (q k : ℕ → ℕ) :
    PositiveRealWindows q k ↔ RealWindows q k := by
  constructor
  · rintro ⟨A, θ, a, pos, N, hw⟩
    let θ' := min θ (1 / 2)
    refine ⟨A, θ', a, lt_min pos (by norm_num), ?_, max N 1, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · intro t ht
      obtain ⟨j, low, high, gap⟩ := hw t ((le_max_left _ _).trans ht)
      have one : 1 ≤ (q j : ℝ) := ((le_max_right _ _).trans ht).trans low
      exact ⟨j, low, high, (Real.rpow_le_rpow_of_exponent_le one (min_le_left _ _)).trans gap⟩
  · rintro ⟨A, θ, a, pos, _, N, hw⟩
    exact ⟨A, θ, a, pos, N, hw⟩

private theorem real_criterion (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (q k : ℕ → ℕ) (card : ∀ i, Fintype.card (K i) = q i) (hk : BoundedCaps q k) :
    (PositiveRealWindows q k ↔ FrequentVerifiers K q k) ∧
    (FrequentVerifiers K q k ↔ FrequentCycles K q k) := by
  obtain ⟨verifiers, cycles⟩ := projection_criterion K card hk
  exact ⟨(positive_real_windows q k).trans ((real_thresholds q k).trans verifiers), cycles⟩

/-- The real-scale window condition, the common-order verifier condition,
and the cycle condition are equivalent on both indexings. -/
theorem proposition3 (k : ℕ → ℕ) :
    (BoundedCaps primeOrders k →
      (PositiveRealWindows primeOrders k ↔ FrequentVerifiers primeIndex primeOrders k) ∧
      (FrequentVerifiers primeIndex primeOrders k ↔ FrequentCycles primeIndex primeOrders k)) ∧
    (∀ (p : ℕ) [Fact p.Prime], BoundedCaps (powerOrders p) k →
      (PositiveRealWindows (powerOrders p) k ↔ FrequentVerifiers (extIndex p) (powerOrders p) k) ∧
      (FrequentVerifiers (extIndex p) (powerOrders p) k ↔ FrequentCycles (extIndex p) (powerOrders p) k)) :=
  ⟨real_criterion primeIndex primeOrders k (fun _ => ZMod.card _),
    fun p _ => real_criterion (extIndex p) (powerOrders p) k (extIndex_card p)⟩

/-- The factorially spaced exceptional caps fail all three conditions. -/
theorem proposition3_sparse (p : ℕ) [Fact p.Prime] :
    let q := powerOrders p
    let k := sparseCap p
    ¬ PositiveRealWindows q k ∧ ¬ FrequentVerifiers (extIndex p) q k ∧
      ¬ FrequentCycles (extIndex p) q k := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨win, ver, cyc⟩ := sparse_failure p hp (extIndex p) (extIndex_card p)
  exact ⟨mt (positive_real_windows _ _).mp win, ver, cyc⟩

#print axioms Andreev.Paper.proposition2
#print axioms Andreev.Paper.proposition2_cube
#print axioms Andreev.Paper.proposition3
#print axioms Andreev.Paper.proposition3_sparse

end Andreev.Paper
