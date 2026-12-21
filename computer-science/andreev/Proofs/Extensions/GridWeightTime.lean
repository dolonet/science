import GridInterpolate
import FieldArithmetic
import CubeTime

namespace Andreev.Bit

open Andreev.Lines

theorem FieldTime.gridWeightTime {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : ∀ i, Numbering (K i)} {e : ∀ i, Numbering (T i)}
    {a : ∀ i, T i → K i} {b : ∀ i, K i} {j : ∀ i, T i}
    (h : FieldTime x z) (sz : SizeTime x e) (nodes : MapTime x e z a)
    (arg : ValueTime x z b) (index : ValueTime x e j) :
    ValueTime x z (fun i => gridWeight (a i) (b i) (j i)) := by
  unfold gridWeight
  refine h.prod sz (fun i k => if j i = k then 1 else (b i - a i k) / (a i (j i) - a i k)) ?_
  intro J B _ y s k env other
  have field := h.pull s env
  have node := nodes.pull s env
  have selected := index.pull s env
  have atOther := node.apply field.size other
  have atSelected := node.apply field.size selected
  exact ValueTime.iteProp (selected.eq other) field.one
    (field.div (field.sub (arg.pull s env) atOther) (field.sub atSelected atOther))

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.gridWeightTime
