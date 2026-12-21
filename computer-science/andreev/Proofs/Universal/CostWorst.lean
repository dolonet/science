import CostReadable

namespace Andreev.Cost

open DG285.Plane Andreev.Network

/-- The difficult circuit is chosen before the field and the table.
The same circuit works for every fixed list-width bound. -/
theorem worst_case (s : ℕ) (hs : 64 ≤ s) :
    ∃ n g : ℕ, g ≤ s ∧ ∃ c : RawCircuit n g,
      ∀ {K : Type} [Field K] [Fintype K] (T : ReadableTable K (johnson (Fintype.card K)) c.accepted)
        (H : ℕ), 1 ≤ H → (∀ i b, (T.symbols i b).card ≤ H) →
          (s : ℝ)^2 * Real.logb 2 s <
            32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  obtain ⟨c,hc⟩ := or_circuit ((s+1)/2) (by omega)
  refine ⟨_,_,?_,c,?_⟩
  · omega
  · intro K _ _ T H hH small
    exact readable_lower hs hH T small (fun x => (hc x).mpr)

#print axioms worst_case

end Andreev.Cost
