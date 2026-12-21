import FreeData
import CostJohnson

namespace Andreev.Paper

open Andreev.Cost Andreev.Network DG285.Plane

abbrev JohnsonCatalogue (K : Type) [Field K] [Fintype K] (s b B : ℕ) :=
  Catalogue K (johnson (Fintype.card K)) s b B

/-- One field suffices for every individual circuit and for one covering catalogue. -/
def SharedUpper (s A B : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ) (t : JohnsonCatalogue K s b B),
    (Fintype.card K : ℝ) ≤ A * (s : ℝ)^2 * Real.logb 2 s ∧
    AllSingle K (johnson (Fintype.card K)) s ∧
    (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
    t.SingleData ∧ ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true

/-- The field and all addresses and lists are fixed before the source circuit. -/
def SingletonUpper (s A B : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (b : ℕ) (t : JohnsonCatalogue K s b B),
    (Fintype.card K : ℝ) ≤ A * (s : ℝ)^2 * (Real.logb 2 s)^3 ∧
    (s : ℝ) * Real.logb 2 s ≤ b ∧ (b : ℝ) ≤ 20480 * s * Real.logb 2 s ∧
    t.SingleData ∧ t.SingleSwitches

/-- The single hard circuit works for every field and every data width. -/
def SeparateLower (s : ℕ) : Prop :=
  ∃ n g : ℕ, g ≤ s ∧ ∃ c : RawCircuit n g,
    ∀ {K : Type} [Field K] [Fintype K] (T : ReadableTable K (johnson (Fintype.card K)) c.accepted)
      (H : ℕ), 1 ≤ H → (∀ i b, (T.symbols i b).card ≤ H) →
      (s : ℝ)^2 * Real.logb 2 s <
        32 * Fintype.card K * (Real.logb 2 ((2 : ℝ) * H))^2

/-- Both common-table lower bounds permit arbitrary data lists. -/
def UniversalLower (s : ℕ) : Prop :=
  ∀ {b B : ℕ} {K : Type} [Field K] [Fintype K] (t : JohnsonCatalogue K s b B),
    (s : ℝ) * Real.logb 2 s / 2 ≤ b ∧
    (s : ℝ)^2 * Real.logb 2 s < 64 * Fintype.card K ∧
    ∀ H : ℕ, 1 ≤ H → t.SwitchWidth H →
      (s : ℝ)^2 * (Real.logb 2 s)^3 <
        4 * Fintype.card K * (Real.logb 2 ((2 : ℝ) * H))^2

/-- Theorem 2. A single size threshold applies to all three comparisons,
including every allowed relaxation of the singleton requirements. -/
theorem theorem2 :
    (∀ q k : ℕ, 2 ≤ q → (k ≤ johnson q ↔ 4 * (k : ℝ)^2 * Real.logb 2 q < q)) ∧
    ∃ N A B A' B' : ℕ, 64 ≤ N ∧ 0 < A ∧ 0 < A' ∧
      ∀ s ≥ N, SharedUpper s A B ∧ SingletonUpper s A' B' ∧
        SeparateLower s ∧ UniversalLower s := by
  obtain ⟨A,B,pos,shared⟩ := shared_order
  obtain ⟨A',B',N',pos',singleton⟩ := single_order
  obtain ⟨Nswitch,switchMin⟩ := catalogue_lower
  obtain ⟨Nlow,lower⟩ := arbitrary_data_lower
  let N := max (max 64 A) (max N' (max Nswitch Nlow))
  refine ⟨fun _ _ h => johnson_test h, N, A, B, A', B', ?_, pos, pos', ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · intro s hs
    have threshold := max_le_iff.mp hs
    have common := max_le_iff.mp threshold.1
    have other := max_le_iff.mp threshold.2
    have bounds := max_le_iff.mp other.2
    refine ⟨shared s common.2, singleton s other.1, worst_case s common.1, ?_⟩
    intro b B K _ _ t
    exact ⟨(switchMin t (H := 1) bounds.1 le_rfl).1, lower t bounds.2⟩

#print axioms theorem2

end Andreev.Paper
