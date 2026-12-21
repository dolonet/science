import WindowScale
import WindowCeiling
import CycleRoom

namespace Andreev.Network

open Andreev.Bit

/-- The order function can repeat field sizes. Only one index is required per window. -/
def DegreeWindow (order k : ℕ → ℕ) : Prop :=
  ∃ A θ : ℝ, 1 < A ∧ 0 < θ ∧ θ < 1 ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    ∃ j : ℕ, t ≤ order j ∧ (order j : ℝ) ≤ (t : ℝ)^A ∧
      (order j : ℝ)^θ ≤ min ((k (order j) : ℝ)+1) ((order j : ℝ)-k (order j))

theorem window_indices {order k : ℕ → ℕ} (hj : ∀ j, j ≤ order j)
    (window : DegreeWindow order k) :
    ∃ C d : ℕ, ∀ i : ℕ, ∃ j : ℕ, j ≤ C * (i+1)^d ∧
      (48504000000 : ℝ) * (512 * ((i : ℝ)+1)^3) ≤ pointBound (order j) (k (order j)) := by
  obtain ⟨A, θ, _, pos, _, N, h⟩ := window
  obtain ⟨r, hr, M, room⟩ := window_room pos
  obtain ⟨B, e, scale⟩ := window_scale hr (max 1 (max N M))
  obtain ⟨C, d, ceil⟩ := window_ceiling A B e
  refine ⟨C, d, fun i => ?_⟩
  obtain ⟨ht, hs⟩ := scale i
  obtain ⟨one, big⟩ := max_le_iff.mp ht
  obtain ⟨start, enough⟩ := max_le_iff.mp big
  obtain ⟨j, low, high, gap⟩ := h _ start
  exact ⟨j, ceil i j _ one (hj j) high,
    (hs _ low).trans (room _ _ (enough.trans low) gap)⟩

#print axioms window_indices

end Andreev.Network
