import CostGate
import ProgramCostLists

open Andreev.Network DG285.ProgramCost

namespace Andreev.Cost

private theorem or_prefix {n : ℕ} (k : ℕ) (hk : k < n) :
    ∃ c : RawCircuit n (n + k), ∀ x,
      c.accepted x ↔ ∃ a : Fin n, a.val ≤ k ∧ x a = true := by
  induction k with
  | zero =>
    let first : Fin n := ⟨0, hk⟩
    let c : RawCircuit n n :=
      { node := fun a => .input a
        input := id
        input_node := fun _ => rfl
        node_input := fun _ _ h => DG285.Grid.Node.input.inj h
        output := first }
    refine ⟨c, fun x => ?_⟩
    change c.eval x (c.input first) = true ↔ _
    rw [eval_input]
    constructor
    · exact fun h => ⟨first, Nat.le_refl _, h⟩
    · rintro ⟨a, ha, hx⟩
      have he : a = first := Fin.ext (Nat.eq_zero_of_le_zero ha)
      simpa only [he] using hx
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    let next : Fin n := ⟨k + 1, hk⟩
    obtain ⟨d, _, hd⟩ := extend_gate c c.output (c.input next) Bool.or
    refine ⟨d, fun x => ?_⟩
    change d.eval x d.output = true ↔ _
    rw [hd, eval_input, Bool.or_eq_true]
    change (c.accepted x ∨ x next = true) ↔ _
    rw [hc]
    constructor
    · rintro (⟨a, ha, hx⟩ | hx)
      · exact ⟨a, by omega, hx⟩
      · exact ⟨next, Nat.le_refl _, hx⟩
    · rintro ⟨a, ha, hx⟩
      by_cases hp : a.val ≤ k
      · exact Or.inl ⟨a, hp, hx⟩
      · have hv : a.val = k + 1 := by omega
        have he : a = next := Fin.ext hv
        exact Or.inr (he ▸ hx)

/-- OR on a nonempty set of inputs uses one fewer gate than input nodes. -/
theorem or_circuit (n : ℕ) (hn : 0 < n) :
    ∃ c : RawCircuit n (n + (n - 1)), ∀ x, c.accepted x ↔ x ≠ (fun _ => false) := by
  obtain ⟨c, hc⟩ := or_prefix (n - 1) (by omega : n - 1 < n)
  refine ⟨c, fun x => ?_⟩
  rw [hc]
  constructor
  · rintro ⟨a, _, hx⟩ hzero
    rw [hzero] at hx
    cases hx
  · intro hnzero
    have hex : ∃ a, x a ≠ false := Function.ne_iff.mp hnzero
    obtain ⟨a, ha⟩ := hex
    have hb : a.val ≤ n - 1 := by
      have := a.isLt
      omega
    exact ⟨a, hb, Bool.eq_true_of_not_eq_false ha⟩

#print axioms Andreev.Cost.or_circuit

end Andreev.Cost
