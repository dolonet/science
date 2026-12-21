import CostGate

namespace Andreev.NearTable

open Andreev.Network Andreev.Cost

def sameWord {j : ℕ} (x : Fin (j+j) → Bool) : Prop :=
  ∀ i : Fin j, x (Fin.castAdd j i) = x (Fin.natAdd j i)

private def equalBits (a b : Bool) : Bool := decide (a = b)

private theorem compare_prefix (j k : ℕ) (hk : k < j) :
    ∃ c : RawCircuit (j+j) (j+j+1+2*k), ∀ x, c.accepted x ↔
      ∀ i : Fin j, i.val ≤ k → x (Fin.castAdd j i) = x (Fin.natAdd j i) := by
  induction k with
  | zero =>
    let first : Fin j := ⟨0, hk⟩
    let inputs : RawCircuit (j+j) (j+j) :=
      { node := fun i => .input i
        input := id
        input_node := fun _ => rfl
        node_input := fun _ _ h => DG285.Grid.Node.input.inj h
        output := Fin.castAdd j first }
    obtain ⟨c, _, hc⟩ := extend_gate inputs
      (inputs.input (Fin.castAdd j first)) (inputs.input (Fin.natAdd j first)) equalBits
    refine ⟨c, fun x => ?_⟩
    unfold RawCircuit.accepted
    rw [hc, eval_input, eval_input]
    simp only [equalBits, decide_eq_true_eq]
    constructor
    · intro he i hi
      have hfirst : i = first := Fin.ext (Nat.eq_zero_of_le_zero hi)
      simpa only [hfirst] using he
    · exact fun h => h first (Nat.le_refl 0)
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    let next : Fin j := ⟨k+1, hk⟩
    obtain ⟨d, hprefix, hd⟩ := extend_gate c
      (c.input (Fin.castAdd j next)) (c.input (Fin.natAdd j next)) equalBits
    obtain ⟨e, _, he⟩ := extend_gate d c.output.castSucc d.output Bool.and
    have hsize : j+j+1+2*k+1+1 = j+j+1+2*(k+1) := by omega
    suffices ∃ e : RawCircuit (j+j) (j+j+1+2*k+1+1), ∀ x, e.accepted x ↔
        ∀ i : Fin j, i.val ≤ k+1 → x (Fin.castAdd j i) = x (Fin.natAdd j i) by
      rwa [hsize] at this
    refine ⟨e, fun x => ?_⟩
    unfold RawCircuit.accepted
    rw [he, hprefix, hd, eval_input, eval_input, Bool.and_eq_true]
    simp only [equalBits, decide_eq_true_eq]
    change (c.accepted x ∧ _) ↔ _
    rw [hc]
    constructor
    · rintro ⟨hleft, hnext⟩ i hi
      by_cases h : i.val ≤ k
      · exact hleft i h
      · have hindex : i = next := Fin.ext (by change i.val = k+1; omega)
        simpa only [hindex] using hnext
    · exact fun h => ⟨fun i hi => h i (by omega), h next (Nat.le_refl _)⟩

/-- Two input words are compared using one equality gate per position and a
chain of AND gates joining the comparisons. -/
theorem compare_words (j : ℕ) (hj : 1 ≤ j) :
    ∃ c : RawCircuit (j+j) (4*j-1), ∀ x, c.accepted x ↔ sameWord x := by
  have hsize : j+j+1+2*(j-1) = 4*j-1 := by omega
  rw [← hsize]
  obtain ⟨c, hc⟩ := compare_prefix j (j-1) (by omega)
  refine ⟨c, fun x => ?_⟩
  rw [hc, sameWord]
  exact ⟨fun h i => h i (by have := i.isLt; omega), fun h i _ => h i⟩

#print axioms Andreev.NearTable.compare_words

end Andreev.NearTable
