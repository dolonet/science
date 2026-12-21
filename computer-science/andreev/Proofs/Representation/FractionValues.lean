import FractionPool

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
  {a b : ∀ i, K i}

/-- Evaluate the denominator and numerator of every fraction at every field element. -/
theorem FieldTime.fractionValues (h : FieldTime x z) (ha : ValueTime x z a)
    (hb : ValueTime x z b) :
    SizeTime x (fun i => fractionNum (z i) (a i) (b i)) ∧
    MatrixTime x (fun i => fractionNum (z i) (a i) (b i)) z z
      (fun i j r => (fractionDen (a i) (b i) j).eval r) ∧
    MatrixTime x (fun i => fractionNum (z i) (a i) (b i)) z z
      (fun i j r => (fractionNumPoly (a i) (b i) j).eval r) := by
  obtain ⟨poolSize, denominators⟩ := h.poolTime ha hb
  have size := poolSize.prod h.size
  have leftSize := (h.cubicIrred ha).sizeSubtype h.size
  have rightSize := (h.cubicIrred hb).sizeSubtype h.size
  have side : MapTime x (fun i => poolNum (z i) (a i) (b i)) z
      (fun i => sideCoeff (a i) (b i)) := by
    refine MapTime.sumDom leftSize rightSize h.size ?_ ?_
    · refine MapTime.build _ leftSize h.size ?_
      intro J B _ w s j env _
      exact ha.pull s env
    · refine MapTime.build _ rightSize h.size ?_
      intro J B _ w s j env _
      exact hb.pull s env
  refine ⟨size, MatrixTime.build _ size h.size h.size ?_,
    MatrixTime.build _ size h.size h.size ?_⟩
  · intro J B _ w s j r env hj hr
    have field := h.pull s env
    exact (denominators.pull s env).apply field.size field.size (hj.fst field.size) hr
  · intro J B _ w s j r env hj hr
    have field := h.pull s env
    have coef := (side.pull s env).apply field.size (hj.fst field.size)
    simpa only [fractionNumPoly, G, eval_mul, eval_C, eval_X, eval_sub] using
      field.mul (hj.snd field.size) (field.mul hr (field.sub hr coef))

#print axioms FieldTime.fractionValues

end Andreev.Bit
