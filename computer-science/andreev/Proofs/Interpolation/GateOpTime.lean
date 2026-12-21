import GatePins

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

/-- Evaluate the operation at a top-level block on two fixed Boolean inputs. -/
theorem WordTime.topOp {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {n m s r : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (bound : WordTime x (fun i => marks (s i)))
    (block : WordTime x (fun i => marks (r i))) (a b : Bool) :
    WordTime x (fun i => [Andreev.Bit.topOp (s i) (C i) (r i) a b]) := by
  have offset := block.sub bound
  have nodes := circuitWord_gateCount_time circuit
  have nodeTest := (bound.le block).ofDecide.truthAnd (offset.lt nodes).ofDecide
  refine nodeTest.truthCases ?_ ?_
  · let J := {i // s i ≤ r i ∧ r i - s i < m i}
    let j (i : J) : Fin (m i.val) := ⟨r i.val - s i.val, i.property.2⟩
    have tag := circuitWord_tag_time (circuit.reindex Subtype.val) j
      (offset.reindex Subtype.val)
    refine (tag.trans (WordTime.symbol _ (fun t => [gateOp t a b]))).congr
      (fun _ => rfl) ?_
    intro i
    simp only [Andreev.Bit.topOp, dif_pos i.property, j]
  · let J := {i // ¬ (s i ≤ r i ∧ r i - s i < m i)}
    have outputBlock := (WordTime.fixed x (marks 2)).mul bound
    have outputTest := (block.equal outputBlock).ofDecide.reindex (Subtype.val : J → I)
    refine outputTest.truthCases ?_ ?_
    · refine (WordTime.fixed _ [a]).congr (fun _ => rfl) ?_
      intro i
      simp only [Andreev.Bit.topOp, dif_neg i.val.property, if_pos i.property]
    · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
      intro i
      simp only [Andreev.Bit.topOp, dif_neg i.val.property, if_neg i.property]

#print axioms WordTime.topOp

end Andreev.Bit
