import GridWeightTime
import FieldArithmetic
import PadRows

namespace Andreev.Bit

open Andreev.Lines Polynomial
open scoped BigOperators

theorem FieldTime.gridEval {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {z : ∀ i, Numbering (K i)} {e : ∀ i, Numbering (T i)}
    {a : ∀ i, T i → K i} {p : ∀ i, Polynomial (K i)}
    (h : FieldTime x z) (sz : SizeTime x e) (nodes : MapTime x e z a)
    (inj : ∀ i, Function.Injective (a i)) (small : ∀ i, (p i).natDegree < Fintype.card (T i))
    (vals : MapTime x e z (fun i j => (p i).eval (a i j))) :
    MapTime x z z (fun i v => (p i).eval v) := by
  refine MapTime.build _ h.size h.size ?_
  intro J B _ y s v env arg
  have field := h.pull s env
  have size := sz.pull s env
  have node := nodes.pull s env
  have values := vals.pull s env
  have interp := field.sum size (fun j k => gridWeight (a (s j)) (v j) k *
    (p (s j)).eval (a (s j) k)) (by
      intro L C _ w t index env' idx
      have f := field.pull t env'
      exact f.mul
        (f.gridWeightTime (size.pull t env') (node.pull t env') (arg.pull t env') idx)
        ((values.pull t env').apply f.size idx))
  refine interp.congr (fun _ => rfl) ?_
  intro j
  exact congrArg (fun q => marks ((z (s j)).rank q).val)
    (grid_eval (a (s j)) (inj (s j)) (p (s j)) (small (s j)) (v j)).symm

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.gridEval
