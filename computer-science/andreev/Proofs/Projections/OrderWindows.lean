import DegreeWindow
import FieldOrders
import SquareWindow

namespace Andreev.VNP

open DG29.NW Andreev.Network

/-- Eventual degree room gives a quadratic window over successive primes. -/
theorem prime_orders {θ : ℝ} (pos : 0 < θ) (small : θ < 1) (k : ℕ → ℕ) (N : ℕ)
    (gap : ∀ q : ℕ, N ≤ q → (q : ℝ)^θ ≤ min ((k q : ℝ)+1) ((q : ℝ)-k q)) :
    DegreeWindow primeAt k := by
  refine ⟨2, θ, by norm_num, pos, small, max 3 N, ?_⟩
  intro t ht
  obtain ⟨three, start⟩ := max_le_iff.mp ht
  obtain ⟨q, hq, low, high⟩ := prime_order (by omega : 2 ≤ t)
  have countPos := Nat.count_strict_mono Nat.prime_two (show 2 < q by omega)
  refine ⟨Nat.count Nat.Prime q - 1, ?_⟩
  rw [primeAt, Nat.sub_add_cancel (by omega), Nat.nth_count hq]
  refine ⟨low, ?_, gap q (start.trans low)⟩
  rw [Real.rpow_two]
  exact_mod_cast high.trans (show 2 * t ≤ t^2 by
    simpa only [pow_two] using Nat.mul_le_mul_right t (show 2 ≤ t by omega))

/-- Eventual degree room gives a quadratic window in each fixed characteristic. -/
theorem power_orders (p : ℕ) [hp : Fact p.Prime] {θ : ℝ}
    (pos : 0 < θ) (small : θ < 1) (k : ℕ → ℕ) (N : ℕ)
    (gap : ∀ q : ℕ, N ≤ q → (q : ℝ)^θ ≤ min ((k q : ℝ)+1) ((q : ℝ)-k q)) :
    DegreeWindow (fun j => Fintype.card (extIndex p j)) k := by
  refine square_window p k pos small N (fun j hj => ?_)
  exact gap _ (hj.trans ((Nat.lt_two_pow j).le.trans
    (Nat.lt_pow_self hp.out.one_lt (2^j)).le))

end Andreev.VNP

#print axioms Andreev.VNP.prime_orders
#print axioms Andreev.VNP.power_orders
