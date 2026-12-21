import GridPad
import CircuitWord
import Compiler
import WordArith
import WordCases

namespace Andreev.Bit

open Andreev.Network Andreev.Lines Andreev.Unroll

private theorem gridPad_addresses {n m s : ℕ} (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (j : Fin s) (hj : j.val < m) :
    (leftAddress (forgetColumn (gridPad c hs hm)) j).val =
        (leftAddress c ⟨j.val, hj⟩).val ∧
    (rightAddress (forgetColumn (gridPad c hs hm)) j).val =
        (rightAddress c ⟨j.val, hj⟩).val := by
  unfold leftAddress rightAddress
  have hn : (forgetColumn (gridPad c hs hm)).node j = c.node ⟨j.val, hj⟩ :=
    dif_pos hj
  rw [hn]
  cases c.node ⟨j.val, hj⟩ <;> exact ⟨rfl, rfl⟩

/-- Encode a circuit padded with false constants in word time. -/
theorem grid_pad_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n m s : I → ℕ} {c : ∀ i, RawCircuit (n i) (m i)}
    (h : WordTime x (fun i => circuitWord (c i)))
    (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) (hm : ∀ i, m i ≤ s i) :
    WordTime x (fun i => circuitWord (forgetColumn (gridPad (c i) (hs i) (hm i)))) := by
  let C := fun i => forgetColumn (gridPad (c i) (hs i) (hm i))
  let J := (i : I) × Fin (s i)
  let w := fun k : J => wordPair (x k.1) (marks k.2.val)
  have hJ : WordTime w (fun k : J => marks k.2.val) := (WordTime.self w).right
  have hc : WordTime w (fun k : J => circuitWord (c k.1)) :=
    (WordTime.self w).left.trans (h.reindex fun k : J => k.1)
  have test := hJ.lt (circuitWord_gateCount_time hc)
  let j := fun k : {k : J // decide (k.2.val < m k.1) = true} =>
    (⟨k.val.2.val, of_decide_eq_true k.property⟩ : Fin (m k.val.1))
  have oldNode (k : {k : J // decide (k.2.val < m k.1) = true}) :
      (C k.val.1).node k.val.2 = (c k.val.1).node (j k) :=
    dif_pos (of_decide_eq_true k.property)
  have newNode (k : {k : J // decide (k.2.val < m k.1) = false}) :
      (C k.val.1).node k.val.2 = .constant false :=
    dif_neg (of_decide_eq_false k.property)
  have output : WordTime x (fun i => marks (c i).output.val) :=
    circuitWord_output_time h
  refine circuitWord_time C (circuitWord_inputCount_time h) size output ?_ ?_ ?_ ?_
  · refine test.cases ?_ ?_
    · refine (circuitWord_tag_time (hc.reindex Subtype.val) j
        (hJ.reindex Subtype.val)).congr (fun _ => rfl) ?_
      intro k
      rw [oldNode k]
    · refine (WordTime.fixed _ [Sum.inr (.inl false)]).congr (fun _ => rfl) ?_
      intro k
      rw [newNode k]
      rfl
  · refine test.cases ?_ ?_
    · refine (circuitWord_leftAddress_time (hc.reindex Subtype.val) j
        (hJ.reindex Subtype.val)).congr (fun _ => rfl) ?_
      intro k
      exact congrArg marks
        (gridPad_addresses (c k.val.1) (hs k.val.1) (hm k.val.1) k.val.2
          (of_decide_eq_true k.property)).1.symm
    · refine (circuitWord_output_time (hc.reindex Subtype.val)).congr (fun _ => rfl) ?_
      intro k
      simp only [leftAddress, newNode k]
      rfl
  · refine test.cases ?_ ?_
    · refine (circuitWord_rightAddress_time (hc.reindex Subtype.val) j
        (hJ.reindex Subtype.val)).congr (fun _ => rfl) ?_
      intro k
      exact congrArg marks
        (gridPad_addresses (c k.val.1) (hs k.val.1) (hm k.val.1) k.val.2
          (of_decide_eq_true k.property)).2.symm
    · refine (circuitWord_output_time (hc.reindex Subtype.val)).congr (fun _ => rfl) ?_
      intro k
      simp only [rightAddress, newNode k]
      rfl
  · let Inputs := (i : I) × Fin (n i)
    let w := fun k : Inputs => wordPair (x k.1) (marks k.2.val)
    have hJ : WordTime w (fun k : Inputs => marks k.2.val) := (WordTime.self w).right
    have hc : WordTime w (fun k : Inputs => circuitWord (c k.1)) :=
      (WordTime.self w).left.trans (h.reindex fun k : Inputs => k.1)
    exact circuitWord_inputAddress_time hc (fun k : Inputs => k.2) hJ

#print axioms Andreev.Bit.grid_pad_time

end Andreev.Bit
