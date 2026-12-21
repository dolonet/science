import ReadableTable
import LogGrowth
import JohnsonCeil

namespace Andreev.Network

open DG285.Plane Andreev.Routing

/-- The order bound in the corollary suffices throughout the interval. -/
theorem johnson_interval {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K]
    (h : (2 : ℝ)^128 * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ Fintype.card K)
    (hl : johnson (Fintype.card K) ≤ k) (hu : k ≤ Fintype.card K / 3) :
    Nonempty (ReadableTable K k c.accepted) := by
  have room := (johnson_ceil hs Fintype.one_lt_card
    (log_growth hs Fintype.one_lt_card h)).1
  apply prescribed_field hs c hm K _ hu
  exact room.trans (min_le_min (by exact_mod_cast hl) le_rfl)

/-- At the strict cutoff itself, no separate upper bound is needed. -/
theorem johnson_field {s n m : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K]
    (h : (2 : ℝ)^128 * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ Fintype.card K) :
    Nonempty (ReadableTable K (johnson (Fintype.card K)) c.accepted) := by
  obtain ⟨hl,hu⟩ := johnson_ceil hs Fintype.one_lt_card
    (log_growth hs Fintype.one_lt_card h)
  exact prescribed_field hs c hm K hl hu

#print axioms johnson_interval
#print axioms johnson_field

end Andreev.Network
