import RawCircuit

namespace Andreev.Lines

open Andreev.Network

variable {n m s : ℕ}

/-- Pad to exactly `s` nodes with false constants and choose an off-diagonal column. -/
def gridPad (c : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s) : DG285.Grid.Circuit n s where
  node j := if h : j.val < m then c.node ⟨j.val, h⟩ else .constant false
  input i := Fin.castLE hm (c.input i)
  input_node i := by
    dsimp only
    exact (dif_pos (c.input i).isLt).trans (c.input_node i)
  node_input j a := by
    intro hnode
    dsimp only at hnode ⊢
    split at hnode
    · apply Fin.ext
      change j.val = (c.input a).val
      exact congrArg Fin.val (c.node_input _ a hnode)
    · cases hnode
  output := Fin.castLE hm c.output
  outputColumn := if c.output.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  outputColumn_ne := by
    intro h
    apply_fun Fin.val at h
    split at h <;> simp_all

/-- Padding preserves the evaluation of every original node. -/
theorem grid_pad_eval (c : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s)
    (x : Fin n → Bool) (j : Fin m) :
    DG285.Grid.eval (gridPad c hs hm) x (Fin.castLE hm j) = c.eval x j := by
  have hn : (gridPad c hs hm).node (Fin.castLE hm j) = c.node j :=
    dif_pos j.isLt
  rw [DG285.Grid.eval, RawCircuit.eval, hn]
  apply congrArg (DG285.Grid.compute (c.node j) x)
  funext p
  exact grid_pad_eval c hs hm x (DG285.Grid.predecessor j p)
termination_by j.val
decreasing_by exact p.isLt

theorem grid_pad_accepted (c : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s)
    (x : Fin n → Bool) :
    DG285.Grid.accepted (gridPad c hs hm) x ↔ c.accepted x := by
  change DG285.Grid.eval (gridPad c hs hm) x (Fin.castLE hm c.output) = true ↔
    c.eval x c.output = true
  rw [grid_pad_eval]

#print axioms Andreev.Lines.gridPad
#print axioms Andreev.Lines.grid_pad_eval
#print axioms Andreev.Lines.grid_pad_accepted

end Andreev.Lines
