import PlanCircuit
import TimedProgram
import OrderPlan

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

universe u

/-- The factor g is fixed before the input type and the family of plans. -/
theorem plan_circuits_size (A : Type) [Fintype A] (a0 : A) :
    ∃ g : ℕ, 0 < g ∧ ∀ {I : Type u} {X : Type} [Fintype X] {x : I → List X}
      {n : I → ℕ} {V : I → Type} [∀ i, Fintype (V i)] {e : ∀ i, Numbering (V i)}
      {p : ∀ i, GatePlan A (n i) (V i)}, PlanTime x e p →
      ∃ c : ∀ i, RawCircuit (n i) (total (n i) g ((e i).size+1)),
        WordTime x (fun i => circuitWord (c i)) ∧ ∀ i b, (c i).accepted b ↔ (p i).accepted b := by
  obtain ⟨g,pos,h⟩ := program_circuits_size.{u} A
  refine ⟨g,pos,?_⟩
  intro I X _ x n V _ e p time
  let f := fun i => (e i).sorted (p i).key
  have lt : ∀ i a b, (p i).key a < (p i).key b →
      ((f i).rank a).val < ((f i).rank b).val :=
    fun i _ _ k => (e i).sorted_lt (p i).key k
  obtain ⟨c,run,hc⟩ := h (time.ordered.program lt a0) (fun _ => Nat.succ_pos _)
  exact ⟨c,run,fun i b => (p i).correct (f i) (lt i) a0 (c i) b (hc i b)⟩

#print axioms plan_circuits_size

end Andreev.Bit
