import WordMonomials
import ImageSupport

namespace Andreev.Cuts

open Andreev.Projection MvPolynomial

variable {V L : Type}

def hot [DecidableEq L] (w : V → L) (x : V × L) : Bool :=
  decide (w x.1 = x.2)

def hotWeight (x : V × L) (b : Bool) : Factor ℝ (V × L) :=
  if b then .inr x else .inl 1

theorem hot_injective [DecidableEq L] :
    Function.Injective (hot : (V → L) → V × L → Bool) := by
  intro w z h
  funext i
  have eq := congrFun h (i, z i)
  simpa [hot] using eq

theorem hot_prod [Fintype V] [Fintype L] [DecidableEq L] (w : V → L) :
    (∏ x : V × L, asPoly (hotWeight x (hot w x))) =
      ∏ i : V, (MvPolynomial.X (i, w i) : MvPolynomial (V × L) ℝ) := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single (w i)]
  · simp [hot, hotWeight, asPoly]
  · intro j _ hj
    simp [hot, hotWeight, asPoly, Ne.symm hj]
  · simp

theorem hot_nonneg (x : V × L) (b : Bool) : 0 ≤ scalar (hotWeight x b) := by
  cases b <;> simp [hotWeight, scalar]

#print axioms Andreev.Cuts.hot_injective
#print axioms Andreev.Cuts.hot_prod
#print axioms Andreev.Cuts.hot_nonneg

end Andreev.Cuts
