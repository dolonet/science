import PlanProgram
import SortPlan
import BlockBounds

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

variable {V A : Type} {n : ℕ}

theorem GatePlan.correct (p : GatePlan A n V) (e : Numbering V)
    (lt : ∀ u v, p.key u < p.key v → (e.rank u).val < (e.rank v).val)
    (a0 : A) {m : ℕ} (C : RawCircuit n m) (x : Fin n → Bool)
    (ok : ∃ z, (p.program e lt a0).Agrees x z ∧ C.eval x C.output = z (e.size+1-1)) :
    C.accepted x ↔ p.accepted x := by
  obtain ⟨z,h,hz⟩ := ok
  obtain ⟨valid,out⟩ := p.program_value e lt a0 x z h
  change C.eval x C.output = z e.size at hz
  rw [RawCircuit.accepted, hz, out]
  constructor
  · exact fun a => ⟨_,valid,a⟩
  · rintro ⟨y,hy,yes⟩
    rw [p.valid_unique hy valid] at yes
    exact yes

theorem plan_circuit_size (A : Type) [Fintype A] (a0 : A) :
    ∃ g : ℕ, 0 < g ∧ ∀ {V : Type} [Fintype V] {n : ℕ}
      (e : Numbering V) (p : GatePlan A n V),
      ∃ c : RawCircuit n (total n g (e.size+1)), ∀ b, c.accepted b ↔ p.accepted b := by
  obtain ⟨g,pos,h⟩ := program_circuit_size A
  refine ⟨g,pos,?_⟩
  intro V _ n e p
  let f := e.sorted p.key
  have lt : ∀ u v, p.key u < p.key v → (f.rank u).val < (f.rank v).val :=
    fun _ _ h => e.sorted_lt p.key h
  obtain ⟨c,hc⟩ := h (p.program f lt a0) (Nat.succ_pos _)
  exact ⟨c,fun b => p.correct f lt a0 c b (hc b)⟩

#print axioms GatePlan.correct
#print axioms plan_circuit_size

end Andreev.Bit
