import EvalTime
import GridCircuitTime

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll

/-- Compute the two argument bits and the result bit of a selected grid record. -/
theorem GridCircuitTime.record {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)} {j : ∀ i, Fin (s i)}
    {b : ∀ i, Fin (n i) → Bool} (h : GridCircuitTime x c)
    (bits : WordTime x (fun i => List.ofFn (b i)))
    (pos : ValueTime x (fun i => Numbering.fin (s i)) j) :
    WordTime x (fun i => [((layout (c i) (b i)).record (j i)).left]) ∧
    WordTime x (fun i => [((layout (c i) (b i)).record (j i)).right]) ∧
    WordTime x (fun i => [((layout (c i) (b i)).record (j i)).result]) := by
  have inputs := (TestTime.ofBools (e := fun i => Numbering.fin (n i)) (a := b) bits).toMap
    (SizeTime.fin (circuitWord_inputCount_time h.word))
  have values := h.word.circuitEval inputs
  have heval : (fun i => (forgetColumn (c i)).eval (b i)) = fun i => eval (c i) (b i) := by
    funext i k
    exact forgetColumn_eval (c i) (b i) k
  rw [heval] at values
  have fixed (v : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => v) :=
    WordTime.fixed x (marks (Numbering.bool.rank v).val)
  have ports := h.word.sourcePortsTime (j := j) pos SizeTime.bool fixed inputs values
  refine ⟨ports.left.toSymbol.congr (fun _ => rfl) ?_,
    ports.right.toSymbol.congr (fun _ => rfl) ?_,
    ((values.apply SizeTime.bool pos).toSymbol).congr (fun _ => rfl) ?_⟩
  · intro i
    simp only [sourcePorts, forgetColumn, layout]
    cases (c i).node (j i) <;> rfl
  · intro i
    simp only [sourcePorts, forgetColumn, layout]
    cases (c i).node (j i) <;> rfl
  · intro i
    simp only [layout]
    cases (c i).node (j i) <;> rfl

#print axioms Andreev.Bit.GridCircuitTime.record

end Andreev.Bit
