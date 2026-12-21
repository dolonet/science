import FieldOrders
import VNPIndices

namespace Andreev.Cuts

open Andreev.Network DG29.NW

def DenseOrders (q : ℕ → ℕ) :=
  ∃ C : ℕ, ∀ t : ℕ, 3 ≤ t → ∃ i, t ≤ q i ∧ q i ≤ C*t

theorem primes_dense : DenseOrders primeAt := by
  refine ⟨2, fun t ht => ?_⟩
  obtain ⟨p,hp,low,high⟩ := prime_order (by omega : 2 ≤ t)
  have h := Nat.count_strict_mono Nat.prime_two (show 2 < p by omega)
  refine ⟨Nat.count Nat.Prime p - 1, ?_⟩
  rw [primeAt, Nat.sub_add_cancel (by omega), Nat.nth_count hp]
  exact ⟨low, high⟩

theorem powers_dense (p : ℕ) [hp : Fact p.Prime] :
    DenseOrders (fun i => p ^ Nat.clog p (i+3)) := by
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨h,_,low,high⟩ := power_order (by omega : 2 ≤ t) hp.out
  refine ⟨t-3,?_⟩
  dsimp only
  rw [Nat.sub_add_cancel ht]
  exact ⟨Nat.le_pow_clog hp.out.one_lt _,
    (Nat.pow_le_pow_right hp.out.pos ((Nat.le_pow_iff_clog_le hp.out.one_lt).mp low)).trans high⟩

def PowerGap (q k : ℕ → ℕ) (α : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ q i →
    (q i : ℝ)^(α-ε) ≤ min ((k (q i) : ℝ)+1) ((q i : ℝ) - k (q i)) ∧
      min ((k (q i) : ℝ)+1) ((q i : ℝ) - k (q i)) ≤ (q i : ℝ)^(α+ε)

def PowerScale (Q : ℕ → ℕ) (d : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    (s : ℝ)^(d-ε) ≤ (Q s : ℝ) ∧ (Q s : ℝ) ≤ (s : ℝ)^(d+ε)

#print axioms primes_dense
#print axioms powers_dense
#print axioms PowerGap
#print axioms PowerScale

end Andreev.Cuts
