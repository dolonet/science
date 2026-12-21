import PaperRangeDeterministic

namespace Andreev.Paper

open Andreev.Bit Andreev.Network Andreev.Nonprime DG285.Membership.FieldInput

/-- The nonprime-field bounds, with the cube-root first minimum in both
alternatives and the extra restriction for the fifth-root gap on cubes. -/
theorem corollary5 :
    ∃ (u : UniversalFamily) (C c : ℝ), 0 < C ∧ 0 < c ∧ ProgramTime ∧
      (∀ (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime],
        2 ≤ h → Fintype.card K = p^h → ∀ k : ℕ,
        TablesAt u K k
          (fun s => Margin C c (Fintype.card K) h k
            (((s : ℝ) + 2) * Real.logb 2 (Fintype.card K)))
          (fun s => Margin C c (Fintype.card K) h k
            (programScale s * Real.logb 2 (Fintype.card K)))) ∧
      (∀ {p h k : ℕ}, 2 ≤ p → 2 ≤ h →
        (∀ s : ℕ, 2 ≤ s →
          Margin C c (p^h) h k (((s : ℝ) + 2) * Real.logb 2 (p^h : ℕ)) → k < p^h) ∧
        (∀ s : CircuitSize,
          Margin C c (p^h) h k (programScale s * Real.logb 2 (p^h : ℕ)) → k < p^h)) ∧
      (∀ (I : Type) (a : I → RangeCircuit),
        (∀ i, 2 ≤ (a i).h ∧ Margin C c (a i).q (a i).h (a i).k (a i).scale) →
        ∃ (small : ∀ i, (a i).s ≤ (a i).q) (w : ∀ i, (a i).Table),
          SingleCost (fun i => (a i).word) (fun i => ((a i).request (small i)).number) w) ∧
      (∀ (I : Type) (a : I → RangeFamily),
        (∀ i, 2 ≤ (a i).h ∧ Margin C c (a i).q (a i).h (a i).k (a i).scale) →
        ∃ (small : ∀ i, u.gates (a i).size ≤ (a i).q) (w : ∀ i, (a i).Table u),
          FamilyRequest.Cost (fun i => (a i).request u (small i)) w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨B, C, c, pos, short, applyBudget⟩ := Nonprime.constants u
  refine ⟨u, C, c, pos, short, ToProgram.order, ?_, ?_, ?_, ?_⟩
  · intro K _ _ p h _ hh card k
    have budget := applyBudget (k := k) (Fact.out : p.Prime).two_le hh
    refine ⟨?_, ?_⟩
    · intro s n m hs a hm margin
      rw [card] at margin
      exact (budget.1 s hs margin).given K card a hm
    · intro s margin
      rw [card] at margin
      exact (budget.2 s margin).given K card (u.circuit s) le_rfl
  · intro p h k hp hh
    have budget := applyBudget (k := k) hp hh
    exact ⟨fun s hs margin => (budget.1 s hs margin).below,
      fun s margin => (budget.2 s margin).below⟩
  · intro I a ha
    have budget (i : I) :=
      (applyBudget (k := (a i).k) (a i).hp.out.two_le (ha i).1).1 _ (a i).hs (ha i).2
    have small (i : I) : (a i).s ≤ (a i).q := (budget i).fits
    obtain ⟨w, cost⟩ := FieldRequest.nonprime_cost (fun i => (a i).request (small i)) budget
    exact ⟨small, w, cost⟩
  · intro I a ha
    have budget (i : I) :=
      (applyBudget (k := (a i).k) (a i).hp.out.two_le (ha i).1).2 (a i).size (ha i).2
    have small (i : I) : u.gates (a i).size ≤ (a i).q := (budget i).fits
    obtain ⟨w, cost⟩ := FamilyRequest.nonprime_cost (fun i => (a i).request u (small i)) budget
    exact ⟨small, w, cost⟩

#print axioms corollary5

end Andreev.Paper
