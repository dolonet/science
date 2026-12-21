import Grid

namespace Andreev.Network

/-- A circuit before choosing a column for the off-diagonal acceptance test. -/
structure RawCircuit (n m : ℕ) where
  node : (j : Fin m) → DG285.Grid.Node n j.val
  input : Fin n → Fin m
  input_node : ∀ a, node (input a) = .input a
  node_input : ∀ j a, node j = .input a → j = input a
  output : Fin m

namespace RawCircuit

variable {n m : ℕ}

def eval (c : RawCircuit n m) (b : Fin n → Bool) (j : Fin m) : Bool :=
  DG285.Grid.compute (c.node j) b (fun p => eval c b (DG285.Grid.predecessor j p))
termination_by j.val
decreasing_by exact p.isLt

def accepted (c : RawCircuit n m) (b : Fin n → Bool) : Prop :=
  c.eval b c.output = true

/-- Inclusion of the unchanged prefix preserves evaluation. -/
private theorem eval_prefix {t : ℕ} (c : RawCircuit n m) (d : DG285.Grid.Circuit n t)
    (h : m ≤ t) (hn : ∀ j, d.node (Fin.castLE h j) = c.node j)
    (b : Fin n → Bool) (j : Fin m) :
    DG285.Grid.eval d b (Fin.castLE h j) = c.eval b j := by
  rw [DG285.Grid.eval, eval, hn]
  apply congrArg (DG285.Grid.compute (c.node j) b)
  funext p
  exact eval_prefix c d h hn b (DG285.Grid.predecessor j p)
termination_by j.val
decreasing_by exact p.isLt

private def appendConstant (c : RawCircuit n m) : DG285.Grid.Circuit n (m + 1) where
  node := Fin.lastCases (.constant false) c.node
  input a := (c.input a).castSucc
  input_node a := by simpa only [Fin.lastCases_castSucc] using c.input_node a
  node_input j := by
    refine Fin.lastCases ?_ ?_ j
    · intro a h
      simp only [Fin.lastCases_last] at h
    · intro i a h
      simp only [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (c.node_input i a h)
  output := c.output.castSucc
  outputColumn := Fin.last m
  outputColumn_ne := by
    intro h
    have hv : m = c.output.val := congrArg Fin.val h
    exact (Nat.ne_of_lt c.output.isLt) hv.symm

/-- An acceptance-test column is available within any size budget of at least two. -/
theorem pad {s n m : ℕ} (c : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s) :
    ∃ t ≤ s, ∃ d : DG285.Grid.Circuit n t, ∀ b, DG285.Grid.accepted d b ↔ c.accepted b := by
  by_cases h : 2 ≤ m
  · let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hji : j ≠ i := by
      intro hij
      have hv : 1 = 0 := congrArg Fin.val hij
      exact Nat.one_ne_zero hv
    obtain ⟨column, hcolumn⟩ : ∃ column : Fin m, column ≠ c.output := by
      by_cases hi : c.output = i
      · exact ⟨j, by simpa only [hi] using hji⟩
      · exact ⟨i, Ne.symm hi⟩
    let d : DG285.Grid.Circuit n m :=
      ⟨c.node, c.input, c.input_node, c.node_input, c.output, column, hcolumn⟩
    refine ⟨m, hm, d, fun b => ?_⟩
    have he : DG285.Grid.eval d b c.output = c.eval b c.output :=
      eval_prefix c d (Nat.le_refl m) (fun _ => rfl) b c.output
    change DG285.Grid.eval d b c.output = true ↔ c.eval b c.output = true
    rw [he]
  · let d := appendConstant c
    refine ⟨m + 1, by omega, d, fun b => ?_⟩
    have hnode (j : Fin m) : d.node (Fin.castLE (Nat.le_succ m) j) = c.node j :=
      Fin.lastCases_castSucc j
    change DG285.Grid.eval d b (Fin.castLE (Nat.le_succ m) c.output) = true ↔
      c.eval b c.output = true
    rw [eval_prefix c d (Nat.le_succ m) hnode b c.output]

#print axioms RawCircuit.pad

end RawCircuit
end Andreev.Network
