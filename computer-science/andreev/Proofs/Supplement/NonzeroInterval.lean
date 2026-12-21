import ExtraCircuit
import ZeroLists
import JohnsonField

namespace Andreev.Network

open DG285.Plane DG29.Shift

/-- All rows contain zero. Counting only the nonzero fitting polynomials
preserves the original accepting inputs, including the empty case. -/
theorem nonzero_interval {s n m k : ℕ} (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K]
    (h : (2 : ℝ)^128 * ((4 * (s + 1) : ℕ) : ℝ)^2 *
      (Real.logb 2 (4 * (s + 1) : ℕ))^3 ≤ Fintype.card K)
    (hl : johnson (Fintype.card K) ≤ k) (hu : k ≤ Fintype.card K / 3) :
    ∃ S : K → Finset K, (∀ x, 0 ∈ S x) ∧
      Nonempty ({f : Fitting S k // f.val.val ≠ 0} ≃ {b // c.accepted b}) := by
  obtain ⟨t,ht,d,⟨e⟩⟩ := extra_circuit c
  obtain ⟨w⟩ := johnson_interval (show 2 ≤ 4 * (s + 1) by omega)
    d (by omega) K h hl hu
  exact zero_lists w e

#print axioms nonzero_interval

end Andreev.Network
