import TraceControls
import AllMonomials
import FieldArithmetic
import NetTime

open DG29.TraceControls
open scoped BigOperators

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {n : I → ℕ} {k : ∀ i, Numbering (K i)}

theorem FieldTime.evalBelow (h : FieldTime x k) (ns : WordTime x (fun i => marks (n i)))
    {U : ∀ i, Poly (K i) (n i)}
    (hu : MapTime x (fun i => Numbering.fin (n i)) k (fun i j => (U i).val.coeff j.val))
    {a : ∀ i, K i} (ha : ValueTime x k a) :
    ValueTime x k (fun i => (U i).val.eval (a i)) := by
  refine (h.sumFin ns (fun i j => (U i).val.coeff j.val * a i ^ j.val) ?_).congr
    (fun _ => rfl) ?_
  · intro J B _ y s j env idx
    have ht := h.pull s env
    exact ht.mul ((hu.pull s env).apply ht.size idx) (ht.pow (ha.pull s env) idx)
  · intro i
    exact congrArg (fun z => marks ((k i).rank z).val)
      (Polynomial.eval_eq_sum_degreeLTEquiv (U i).property (a i)).symm

#print axioms Andreev.Bit.FieldTime.evalBelow

end Andreev.Bit
