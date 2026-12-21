import LiteralRows

namespace Andreev.Modular

open Andreev.Projection
open scoped BigOperators

/-- Distinct polynomials are determined by their selected cells, even when
the rows of the cells depend on the polynomial. -/
theorem pin_count {K U : Type} [Field K] [Fintype K] [Fintype U] {k H : ℕ}
    (f : U ↪ BoundedPolynomial K k) (pool : Fin (k + 1) → Finset (K × K))
    (small : ∀ i, (pool i).card ≤ H)
    (row : U → Fin (k + 1) → K) (hr : ∀ u, Function.Injective (row u))
    (hit : ∀ u i, (row u i, (f u).val.eval (row u i)) ∈ pool i) :
    Fintype.card U ≤ H ^ (k + 1) := by
  classical
  let cells (u : U) (i : Fin (k + 1)) : pool i :=
    ⟨(row u i, (f u).val.eval (row u i)), hit u i⟩
  have injective : Function.Injective cells := by
    intro u v huv
    apply f.injective
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := row u) (hr u)
    · intro i
      rw [Polynomial.eval_sub, sub_eq_zero]
      have hcell := congrArg Subtype.val (congrFun huv i)
      change (row u i, (f u).val.eval (row u i)) =
        (row v i, (f v).val.eval (row v i)) at hcell
      have hrow : row u i = row v i := congrArg Prod.fst hcell
      have heval : (f u).val.eval (row u i) = (f v).val.eval (row v i) :=
        congrArg Prod.snd hcell
      rwa [← hrow] at heval
    · have hdegree : ((f u).val - (f v).val).natDegree ≤ k := by
        simpa only [max_self] using
          Polynomial.natDegree_sub_le_of_le (f u).property (f v).property
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdegree
  calc
    Fintype.card U ≤ Fintype.card (∀ i, ↥(pool i)) :=
      Fintype.card_le_of_injective cells injective
    _ = ∏ i, (pool i).card := by simp only [Fintype.card_pi, Fintype.card_coe]
    _ ≤ ∏ _i : Fin (k + 1), H := Finset.prod_le_prod' fun i _ => small i
    _ = H ^ (k + 1) := by simp

end Andreev.Modular

#print axioms Andreev.Modular.pin_count
