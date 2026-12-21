import ValueTime
import FieldArithmetic
import CubeTime
import LagrangeValues

/-! Polynomial-time evaluation of the monic Lagrange formula. -/

namespace Andreev.Bit

open scoped BigOperators

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (T i)]
  {e : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)}
  {y v : ∀ i, T i → K i}

private theorem FieldTime.differenceProductExcept (field : FieldTime x e)
    (rows : SizeTime x t) (nodes : MapTime x t e y)
    {a : ∀ i, K i} (arg : ValueTime x e a)
    {j : ∀ i, T i} (excluded : ValueTime x t j) :
    ValueTime x e (fun i => by
      classical
      exact ∏ k in Finset.univ.erase (j i), (a i - y i k)) := by
  classical
  let factor (i : I) (k : T i) := if k = j i then 1 else a i - y i k
  refine (field.prod rows factor ?_).congr (fun _ => rfl) ?_
  · intro J B _ w s k env hk
    have ops := field.pull s env
    have node := (nodes.pull s env).apply ops.size hk
    exact ValueTime.iteProp (hk.eq (excluded.pull s env)) ops.one
      (ops.sub (arg.pull s env) node)
  · intro i
    have heq : (∏ k, factor i k) = ∏ k in Finset.univ.erase (j i), (a i - y i k) := by
      rw [← Finset.prod_erase Finset.univ (f := factor i) (a := j i) (by simp [factor])]
      exact Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
    exact congrArg (fun z => marks ((e i).rank z).val) heq

theorem FieldTime.monicValues (field : FieldTime x e)
    (rows : SizeTime x t) (nodes : MapTime x t e y) (values : MapTime x t e v) :
    MapTime x e e (fun i a => Andreev.Trace.monicValue (y i) (v i) a) := by
  classical
  refine MapTime.build _ field.size field.size ?_
  intro J B _ w s a env ha
  have ops := field.pull s env
  have rowSize := rows.pull s env
  have nodeTable := nodes.pull s env
  have valueTable := values.pull s env
  unfold Andreev.Trace.monicValue
  apply ops.add
  · refine ops.prod rowSize (fun i j => a i - y (s i) j) ?_
    intro L C _ z r j input hj
    have localOps := ops.pull r input
    exact localOps.sub (ha.pull r input)
      ((nodeTable.pull r input).apply localOps.size hj)
  · refine ops.sum rowSize _ ?_
    intro L C _ z r j input hj
    have localOps := ops.pull r input
    have localRows := rowSize.pull r input
    have localNodes := nodeTable.pull r input
    have node := localNodes.apply localOps.size hj
    have value := (valueTable.pull r input).apply localOps.size hj
    have denom := localOps.differenceProductExcept localRows localNodes node hj
    have numer := localOps.differenceProductExcept localRows localNodes (ha.pull r input) hj
    simpa only [div_eq_mul_inv] using localOps.mul (localOps.mul value (localOps.inv denom)) numer

#print axioms FieldTime.monicValues

end Andreev.Bit
