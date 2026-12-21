import GatePins

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

private theorem positionTime {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {block : I → ℕ} (size : WordTime x (fun i => marks (block i)))
    (port : ℕ) : WordTime x (fun i => marks (4 * block i + port)) :=
  ((WordTime.fixed x (marks 4)).mul size).add (WordTime.fixed x (marks port))

/-- Decide whether the destination port directly uses the source port. -/
theorem WordTime.gateNeed {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {n m s a b : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i)))
    (src : WordTime x (fun i => marks (a i)))
    (dst : WordTime x (fun i => marks (b i))) :
    WordTime x (fun i => [truthBit (Andreev.Bit.gateNeed (s i) (C i) (a i) (b i))]) := by
  have inputs : SizeTime x (fun i => Numbering.fin (n i)) :=
    circuitWord_inputCount_time circuit
  have nodes : SizeTime x (fun i => Numbering.fin (m i)) :=
    circuitWord_gateCount_time circuit
  have dataTest : TestTime x (fun i => Numbering.fin (n i))
      (fun i j => a i = 4 * j.val ∧ b i = 4 * (s i + ((C i).input j).val)) := by
    refine TestTime.build _ inputs ?_
    intro J B _ y r j env arg
    have address := circuitWord_inputAddress_time (env.trans (circuit.reindex r)) j arg
    have source := positionTime arg 0
    have target := positionTime ((env.trans (bound.reindex r)).add address) 0
    exact ((env.trans (src.reindex r)).equal source).ofDecide.truthAnd
      ((env.trans (dst.reindex r)).equal target).ofDecide
  have leftTest : TestTime x (fun i => Numbering.fin (m i))
      (fun i j => GateLeft (gateTag ((C i).node j)) = true ∧
        a i = 4 * (s i + (leftAddress (C i) j).val) + 2 ∧ b i = 4 * (s i + j.val)) := by
    refine TestTime.build _ nodes ?_
    intro J B _ y r j env arg
    have words := env.trans (circuit.reindex r)
    have offset := env.trans (bound.reindex r)
    have tag := circuitWord_tag_time words j arg
    have enabled := tag.trans (WordTime.symbol _ (fun t => [truthBit (GateLeft t = true)]))
    have address := circuitWord_leftAddress_time words j arg
    have source := positionTime (offset.add address) 2
    have target := positionTime (offset.add arg) 0
    exact enabled.truthAnd (((env.trans (src.reindex r)).equal source).ofDecide.truthAnd
      ((env.trans (dst.reindex r)).equal target).ofDecide)
  have rightTest : TestTime x (fun i => Numbering.fin (m i))
      (fun i j => GateRight (gateTag ((C i).node j)) = true ∧
        a i = 4 * (s i + (rightAddress (C i) j).val) + 2 ∧ b i = 4 * (s i + j.val) + 1) := by
    refine TestTime.build _ nodes ?_
    intro J B _ y r j env arg
    have words := env.trans (circuit.reindex r)
    have offset := env.trans (bound.reindex r)
    have tag := circuitWord_tag_time words j arg
    have enabled := tag.trans (WordTime.symbol _ (fun t => [truthBit (GateRight t = true)]))
    have address := circuitWord_rightAddress_time words j arg
    have source := positionTime (offset.add address) 2
    have target := positionTime (offset.add arg) 1
    exact enabled.truthAnd (((env.trans (src.reindex r)).equal source).ofDecide.truthAnd
      ((env.trans (dst.reindex r)).equal target).ofDecide)
  have outputSource := positionTime (bound.add (circuitWord_output_time circuit)) 2
  have outputTarget := positionTime ((WordTime.fixed x (marks 2)).mul bound) 0
  have outputTest := (src.equal outputSource).ofDecide.truthAnd (dst.equal outputTarget).ofDecide
  exact (dataTest.any inputs).truthOr
    ((leftTest.any nodes).truthOr ((rightTest.any nodes).truthOr outputTest))

#print axioms WordTime.gateNeed

end Andreev.Bit
