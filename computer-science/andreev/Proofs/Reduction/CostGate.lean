import RawCircuit

namespace Andreev.Cost

open Andreev.Network
open DG285.Grid (compute predecessor)

private def appendBinary {n m : ℕ} (c : RawCircuit n m)
    (p q : Fin m) (op : Bool → Bool → Bool) : RawCircuit n (m + 1) where
  node := Fin.lastCases (.binary p q op) c.node
  input a := (c.input a).castSucc
  input_node a := by
    simpa only [Fin.lastCases_castSucc] using c.input_node a
  node_input := by
    refine Fin.lastCases ?_ ?_
    · intro a h
      dsimp only at h
      rw [Fin.lastCases_last] at h
      cases h
    · intro j a h
      dsimp only at h
      rw [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (c.node_input j a h)
  output := Fin.last m

private theorem eval_append_prefix {n m : ℕ} (c : RawCircuit n m) (p q : Fin m)
    (op : Bool → Bool → Bool) (x : Fin n → Bool) (j : Fin m) :
    (appendBinary c p q op).eval x j.castSucc = c.eval x j := by
  have hn : (appendBinary c p q op).node j.castSucc = c.node j :=
    Fin.lastCases_castSucc j
  rw [RawCircuit.eval, RawCircuit.eval, hn]
  apply congrArg (compute (c.node j) x)
  funext k
  exact eval_append_prefix c p q op x (predecessor j k)
termination_by j.val
decreasing_by exact k.isLt

theorem extend_gate {n m : ℕ} (c : RawCircuit n m) (p q : Fin m)
    (op : Bool → Bool → Bool) :
    ∃ d : RawCircuit n (m + 1), (∀ x (j : Fin m), d.eval x j.castSucc = c.eval x j) ∧
      ∀ x, d.eval x d.output = op (c.eval x p) (c.eval x q) := by
  let d := appendBinary c p q op
  have hp := eval_append_prefix c p q op
  refine ⟨d, hp, fun x => ?_⟩
  have hn : d.node d.output = .binary p q op := Fin.lastCases_last
  rw [RawCircuit.eval, hn]
  change op (d.eval x p.castSucc) (d.eval x q.castSucc) = _
  rw [hp, hp]

theorem eval_input {n m : ℕ} (c : RawCircuit n m) (x : Fin n → Bool) (a : Fin n) :
    c.eval x (c.input a) = x a := by
  rw [RawCircuit.eval, c.input_node]
  rfl

theorem start_true (n : ℕ) : ∃ c : RawCircuit n (n + 1), ∀ x, c.eval x c.output = true := by
  let c : RawCircuit n (n + 1) :=
    { node := Fin.lastCases (.constant true) (fun a => .input a)
      input := Fin.castSucc
      input_node := fun a => Fin.lastCases_castSucc a
      node_input := by
        refine Fin.lastCases ?_ ?_
        · intro a h
          simp only [Fin.lastCases_last] at h
        · intro j a h
          simp only [Fin.lastCases_castSucc] at h
          exact congrArg Fin.castSucc (DG285.Grid.Node.input.inj h)
      output := Fin.last n }
  refine ⟨c, fun x => ?_⟩
  have hn : c.node c.output = .constant true := by
    simp only [c, Fin.lastCases_last]
  rw [RawCircuit.eval, hn]
  rfl

#print axioms Andreev.Cost.extend_gate
#print axioms Andreev.Cost.eval_input
#print axioms Andreev.Cost.start_true

end Andreev.Cost
