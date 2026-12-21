import Mathlib.Algebra.MonoidAlgebra.Basic
import Andreev.Projection

namespace Andreev.RowState

open AddMonoidAlgebra

variable {I B A R : Type} [Fintype B] [AddCommGroup A] [CommSemiring R]

/-- The coefficient of each state stores its total weight. -/
noncomputable def weights (step : I → B → A) (w : I → B → R) (S : Finset I) :
    AddMonoidAlgebra R A :=
  ∏ i ∈ S, ∑ b, single (step i b) (w i b)

private theorem sum_at {J : Type} (s : Finset J) (f : J → AddMonoidAlgebra R A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    rfl

theorem start [DecidableEq A] (step : I → B → A) (w : I → B → R) (a : A) :
    weights step w ∅ a = if 0 = a then 1 else 0 := by
  rw [weights,Finset.prod_empty,one_def,single_apply]

theorem update [DecidableEq I] (step : I → B → A) (w : I → B → R)
    {S : Finset I} {i : I} (hi : i ∉ S) (a : A) :
    weights step w (insert i S) a = ∑ b, weights step w S (a - step i b) * w i b := by
  rw [weights,Finset.prod_insert hi,mul_comm,Finset.mul_sum,sum_at]
  simp only [mul_single_apply,weights]

private theorem product_single (S : Finset I) (s : I → A) (f : I → R) :
    ∏ i ∈ S, single (s i) (f i) = single (∑ i ∈ S, s i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one_def]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,ih,single_mul_single]

theorem expand [Fintype I] [DecidableEq I] [DecidableEq A] (step : I → B → A) (w : I → B → R) (a : A) :
    weights step w Finset.univ a =
      ∑ y : I → B, if (∑ i, step i (y i)) = a then ∏ i, w i (y i) else 0 := by
  classical
  have eq : weights step w Finset.univ =
      ∑ y : I → B, ∏ i, single (step i (y i)) (w i (y i)) := by
    simpa only [weights, Finset.univ_pi_univ, Finset.mem_univ, dif_pos] using
      Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset B))
        (fun i b => single (step i b) (w i b))
  rw [eq,sum_at]
  apply Finset.sum_congr rfl
  intro y _
  rw [product_single Finset.univ (fun i => step i (y i)) (fun i => w i (y i)),single_apply]

#print axioms Andreev.RowState.start
#print axioms Andreev.RowState.update
#print axioms Andreev.RowState.expand

end Andreev.RowState
