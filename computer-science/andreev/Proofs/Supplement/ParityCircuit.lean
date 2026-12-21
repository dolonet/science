import CostOr
import ModularNode

open Andreev.Network Andreev.Cost

namespace Andreev.Modular

private theorem flag_xor (a b : Bool) :
    flag 2 (Bool.xor a b) = flag 2 a + flag 2 b := by
  cases a <;> cases b <;> decide

private theorem not_eq_true_iff_flag_zero (b : Bool) :
    (!b) = true ↔ flag 2 b = 0 := by
  cases b <;> decide

private theorem parity_prefix {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) :
    ∃ c : RawCircuit n (n + k), ∀ z,
      flag 2 (c.eval z c.output) = ∑ i : Fin (k + 1), flag 2 (z (Fin.castLE hk i)) := by
  induction k with
  | zero =>
    let first : Fin n := Fin.castLE hk 0
    let c : RawCircuit n n :=
      { node := fun i => .input i
        input := id
        input_node := fun _ => rfl
        node_input := fun _ _ h => DG285.Grid.Node.input.inj h
        output := first }
    refine ⟨c, fun z => ?_⟩
    change flag 2 (c.eval z (c.input first)) = _
    rw [eval_input, Fin.sum_univ_one]
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    let next : Fin n := Fin.castLE hk (Fin.last (k + 1))
    obtain ⟨d, _, hd⟩ := extend_gate c c.output (c.input next) Bool.xor
    refine ⟨d, fun z => ?_⟩
    rw [hd, eval_input, flag_xor, hc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.castLE_castSucc, next]

/-- Even parity on a nonempty input uses one gate per input node. -/
theorem parity_circuit (n : ℕ) (hn : 0 < n) :
    ∃ c : RawCircuit n (n+n), ∀ z, c.accepted z ↔
      (∑ i, (if z i = true then (1 : ZMod 2) else 0)) = 0 := by
  have hk : n - 1 + 1 = n := by omega
  obtain ⟨c, hc⟩ := parity_prefix (n - 1) hk.le
  obtain ⟨d, _, hd⟩ := extend_gate c c.output c.output (fun a _ => !a)
  have hm : n + (n - 1) + 1 = n + n := by omega
  rw [← hm]
  refine ⟨d, fun z => ?_⟩
  change d.eval z d.output = true ↔ (∑ i, flag 2 (z i)) = 0
  rw [hd, not_eq_true_iff_flag_zero, hc]
  have hs := Fintype.sum_equiv (finCongr hk)
    (fun i => flag 2 (z (Fin.castLE hk.le i))) (fun i => flag 2 (z i)) (by
      intro i
      rw [finCongr_apply]
      rfl)
  rw [hs]

#print axioms Andreev.Modular.parity_circuit

end Andreev.Modular
