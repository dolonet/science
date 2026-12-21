import GenerateGraph
import PaintTime
import BuildInput

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

/-- The output is the unique passing coloring of this very graph with the
prescribed data-edge outcomes. -/
theorem WordTime.circuitColor (h : WordTime x (fun i => circuitWord (C i)))
    {a : ∀ i, {w // (C i).accepted w}} (ha : WordTime x (fun i => List.ofFn (a i).val)) :
    MapTime x (fun i => vertexNum (n i) (m i)) (fun _ => colorNum)
      (fun i => ((graphEquiv (C i)).symm (a i)).val) := by
  simp only [graph_color]
  exact h.compileNet.paint (h.compileAssignment ha)

theorem BuildInput.graphTime :
    GraphTime BuildInput.word (fun i => vertexNum i.n i.m) (fun i => comparisonNum i.n i.m)
      (fun i => Numbering.fin i.n) (fun i => graph i.c) :=
  WordTime.circuitGraph (C := BuildInput.c) (WordTime.self BuildInput.word).left

theorem BuildInput.colorTime :
    MapTime
      (fun z : (i : BuildInput) × {b // i.c.accepted b} =>
        wordPair z.1.word (List.ofFn z.2.val))
      (fun z => vertexNum z.1.n z.1.m) (fun _ => colorNum)
      (fun z => ((graphEquiv z.1.c).symm z.2).val) := by
  let J := (i : BuildInput) × {b // i.c.accepted b}
  let word (z : J) := z.1.word
  let bits (z : J) := List.ofFn z.2.val
  exact WordTime.circuitColor (C := fun z : J => z.1.c) (a := fun z => z.2)
    (WordTime.fst word bits).left (WordTime.snd word bits)

#print axioms WordTime.circuitColor
#print axioms BuildInput.graphTime
#print axioms BuildInput.colorTime
theorem BuildInput.readBit (i : BuildInput) (a : {b // i.c.accepted b}) (j : Fin i.n) :
    (graph i.c).hit ((graphEquiv i.c).symm a).val ((graph i.c).data j) = a.val j := by
  rw [graph_read, Equiv.apply_symm_apply]

#print axioms BuildInput.readBit

end Andreev.Bit
