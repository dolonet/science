import GridCircuitTime
import EvalTime

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll

theorem GridCircuitTime.row {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)} {j : ∀ i, Fin (s i)}
    {b : ∀ i, Fin (n i) → Bool} (h : GridCircuitTime x c)
    (bits : WordTime x (fun i => List.ofFn (b i)))
    (pos : ValueTime x (fun i => Numbering.fin (s i)) j) :
    WordTime x (fun i => [(layout (c i) (b i)).row (j i)]) := by
  have count := SizeTime.fin (circuitWord_inputCount_time h.word)
  have inputs := (TestTime.ofBools (a := b) (e := fun i => Numbering.fin (n i)) bits).toMap count
  have row := (h.word.circuitEval inputs).apply SizeTime.bool pos
  simpa only [forgetColumn_eval, layout] using row.toSymbol

#print axioms GridCircuitTime.row

end Andreev.Bit
