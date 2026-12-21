import CompactExplicit
import RouterFamily
import CapBelow

namespace Andreev.Bit.Compact

open DG285.ProgramCost Andreev.Cost

/-- The compiler and the common circuit use precisely the same tap order. -/
theorem family : Nonempty Family := by
  obtain ⟨G, gates, c, size, build, ok⟩ := router_circuit
  exact ⟨G, gates, c, size, build, ok⟩

/-- Both constructions in Theorem 3 and the converse. The universal
construction has the exact switch count in both degree regimes. -/
theorem trace_theorem :
    (∃ C B : ℕ, 0 < C ∧ SeparateTraceBound C ∧ OrderBound C B) ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      (1 - ε) * s * Real.logb 2 s ≤ S.card ∧
      (Covering T → UniqueReadout T k →
        (1 - ε) * s * Real.logb 2 s ≤ (Fintype.card K : ℝ) - k - 1) := by
  obtain ⟨v⟩ := family
  exact ⟨(Family.trace.{0} v).1,trace_converse_of_unique⟩

#print axioms family
#print axioms trace_theorem

end Andreev.Bit.Compact
