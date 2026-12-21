import CostLower
import ReadableTable

namespace Andreev.Cost

open Andreev.Network DG285.Plane DG285.ProgramCost

/-- The individual lower bound for readable tables without switches. -/
theorem readable_lower {s H : ℕ} (hs : 64 ≤ s) (hH : 1 ≤ H)
    {K : Type} [Field K] [Fintype K] {P : (Fin ((s+1)/2) → Bool) → Prop}
    (T : ReadableTable K (johnson (Fintype.card K)) P)
    (small : ∀ i b, (T.symbols i b).card ≤ H)
    (ok : ∀ x, x ≠ (fun _ => false) → P x) :
    (s : ℝ)^2 * Real.logb 2 s < 32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  classical
  let programTable : Table (∅ : Finset K) ((s+1)/2) :=
    { label := fun z => (Finset.not_mem_empty _ z.property).elim
      switchAvailable := fun z => (Finset.not_mem_empty _ z.property).elim
      fixedAllowed := fun row => {y | T.matrix row y = true}
      dataAddress := T.address
      dataOutsideSwitch := fun _ => Finset.not_mem_empty _
      dataList := T.symbols
      disjointData := T.disjoint }
  let emptyProgram : Program (∅ : Finset K) :=
    fun z => (Finset.not_mem_empty _ z.property).elim
  refine individual_lower hs hH programTable emptyProgram small ?_
  intro x hx
  let input : {b // P b} := ⟨x, ok x hx⟩
  let f := T.equiv.symm input
  refine ⟨f.val, ⟨fun row _ => f.property row, ?_, ?_⟩⟩
  · intro i
    change f.val.val.eval (T.address i) ∈ T.symbols i (x i)
    simpa only [f, T.equiv.apply_symm_apply] using T.reads f i
  · intro z
    exact (Finset.not_mem_empty _ z.property).elim

#print axioms Andreev.Cost.readable_lower

end Andreev.Cost
