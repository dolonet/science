import CostGate

namespace Andreev.Cost

open Andreev.Network

private theorem eval_change_output {n m : ℕ} (c : RawCircuit n m) (p : Fin m)
    (x : Fin n → Bool) (j : Fin m) :
    ({ c with output := p } : RawCircuit n m).eval x j = c.eval x j := by
  rw [RawCircuit.eval, RawCircuit.eval]
  apply congrArg (DG285.Grid.compute (c.node j) x)
  funext k
  exact eval_change_output c p x (DG285.Grid.predecessor j k)
termination_by j.val
decreasing_by exact k.isLt

theorem append_term {n m t : ℕ} (c : RawCircuit n m) (p : Fin m)
    (row : Fin t → Fin n) :
    ∃ (d : RawCircuit n (m + t)) (a : Fin m → Fin (m + t)),
      (∀ x j, d.eval x (a j) = c.eval x j) ∧
        ∀ x, d.accepted x ↔ c.eval x p = true ∧ ∀ i, x (row i) = true := by
  induction t with
  | zero =>
    refine ⟨{ c with output := p }, id, eval_change_output c p, fun x => ?_⟩
    change ({ c with output := p } : RawCircuit n m).eval x p = true ↔ _
    rw [eval_change_output]
    exact ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, And.left⟩
  | succ t ih =>
    obtain ⟨d, a, hprefix, hterm⟩ := ih (fun i => row i.castSucc)
    obtain ⟨e, heprefix, heoutput⟩ :=
      extend_gate d d.output (d.input (row (Fin.last t))) Bool.and
    refine ⟨e, fun j => (a j).castSucc, fun x j => (heprefix x (a j)).trans (hprefix x j),
      fun x => ?_⟩
    have hsplit : (∀ i, x (row i) = true) ↔
        (∀ i : Fin t, x (row i.castSucc) = true) ∧ x (row (Fin.last t)) = true :=
      ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last t)⟩,
        fun h => Fin.lastCases h.2 h.1⟩
    unfold RawCircuit.accepted at hterm ⊢
    rw [heoutput, eval_input, Bool.and_eq_true, hterm, hsplit, and_assoc]

theorem forbid {n m t : ℕ} (c : RawCircuit n m) (f : Fin n)
    (row : Fin t → Fin n) :
    ∃ d : RawCircuit n (m + t + 1), ∀ x,
      d.accepted x ↔ c.accepted x ∧ ¬ (x f = true ∧ ∀ i, x (row i) = true) := by
  obtain ⟨d, a, hprefix, hterm⟩ := append_term c (c.input f) row
  obtain ⟨e, _, heoutput⟩ := extend_gate d (a c.output) d.output (fun u v => u && !v)
  refine ⟨e, fun x => ?_⟩
  unfold RawCircuit.accepted at hterm ⊢
  rw [heoutput, hprefix, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [Ne, hterm, eval_input]

#print axioms Andreev.Cost.append_term
#print axioms Andreev.Cost.forbid

end Andreev.Cost
