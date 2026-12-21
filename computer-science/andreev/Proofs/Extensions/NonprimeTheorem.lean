import LiftGiven
import LiftMachine
import LiftConstants

namespace Andreev.Bit

open Andreev.Network Andreev.Nonprime DG285.Membership.FieldInput

/-- Both alternatives for the gap, for one circuit and a full programmable family.
The same request machines can handle inputs from either alternative. -/
theorem nonprime_theorem :
    ∃ (u : UniversalFamily) (C c : ℝ), 0 < C ∧ 0 < c ∧
    OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) ∧
    (∀ (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime],
      2 ≤ h → Fintype.card K = p^h → ∀ k : ℕ,
      (∀ {s n m : ℕ}, 2 ≤ s → ∀ a : RawCircuit n m, m ≤ s →
        Margin C c (Fintype.card K) h k (((s : ℝ)+2) * Real.logb 2 (Fintype.card K)) →
          Nonempty (ReadableTable K k a.accepted)) ∧
      (∀ s : CircuitSize, Margin C c (Fintype.card K) h k
        (programScale s * Real.logb 2 (Fintype.card K)) →
          Nonempty (ReadableTable K k (u.circuit s).accepted))) ∧
    (∀ {I : Type} (i : I → FieldRequest), (∀ j, 2 ≤ (i j).f.natDegree) →
      (∀ j, Margin C c (Q (i j).f) (i j).f.natDegree (i j).k
        ((((i j).s : ℝ)+2) * Real.logb 2 (Q (i j).f))) →
      ∃ w : ∀ j, (i j).Table, SingleCost (fun j => (i j).word) (fun j => (i j).number) w) ∧
    (∀ {I : Type} (i : I → FamilyRequest u), (∀ j, 2 ≤ (i j).f.natDegree) →
      (∀ j, Margin C c (Q (i j).f) (i j).f.natDegree (i j).k
        (programScale (i j).size * Real.logb 2 (Q (i j).f))) →
      ∃ w : ∀ j, (i j).setup.Table, FamilyRequest.Cost i w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨B,C,c,pos,short,applyBudget⟩ := Nonprime.constants u
  refine ⟨u,C,c,pos,short,ToProgram.order,?_,?_,?_⟩
  · intro K _ _ p h _ hh card k
    have H := applyBudget (k := k) (Fact.out : p.Prime).two_le hh
    constructor
    · intro s n m hs a hm margin
      rw [card] at margin
      exact (H.1 s hs margin).given K card a hm
    · intro s margin
      rw [card] at margin
      exact (H.2 s margin).given K card (u.circuit s) le_rfl
  · intro I i hh margin
    exact FieldRequest.nonprime_cost i (fun j =>
      (applyBudget (k := (i j).k) (i j).hp.out.two_le (hh j)).1 _ (i j).hs (margin j))
  · intro I i hh margin
    exact FamilyRequest.nonprime_cost i (fun j =>
      (applyBudget (k := (i j).k) (i j).hp.out.two_le (hh j)).2 _ (margin j))

#print axioms nonprime_theorem

end Andreev.Bit
