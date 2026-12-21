import DigitProducts
import CubicFactors

/-! Character labels of the quotient of the first ordered root by the fixed product. -/

open Polynomial Multiplicative
open scoped BigOperators

namespace Andreev.Digits

variable {E J : Type*} [Field E] [Fintype J]

/-- At a row where all factors evaluate to units, the quotient has the pin label
and one centered digit contribution per factor. -/
theorem exists_plus_div_label (χ : Eˣ →* Multiplicative (ZMod 3))
    (g : Eˣ) (H : J → E[X]) (x : E) (v : J → Eˣ)
    (hv : ∀ j, (v j : E) = (H j).eval x) (c : J → Fin 3) :
    ∃ w : Eˣ, (w : E) = (plus H g c).eval x / (∏ j, H j).eval x ∧
      toAdd (χ w) = toAdd (χ g) +
        ∑ j, (((c j).val : ZMod 3) - 1) * toAdd (χ (v j)) := by
  refine ⟨(g * ∏ j, v j ^ (c j).val) / (∏ j, v j), ?_, ?_⟩
  · simp only [Units.val_div_eq_div_val, Units.val_mul, Units.coe_prod,
      Units.val_pow_eq_pow_val, plus, eval_mul, eval_C, eval_prod, eval_pow, hv]
  · simp only [_root_.map_div, map_mul, map_prod, map_pow, toAdd_div, toAdd_mul,
      toAdd_prod, toAdd_pow, nsmul_eq_mul, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, add_sub_assoc]

/-- Complementary digits on a conjugate pair give one contribution in terms
of the representative labeled by `false`. -/
theorem conjugate_label_sum {I : Type*} [Fintype I] (χ : Eˣ →* Multiplicative (ZMod 3))
    (v : I × Bool → Eˣ) (c : I × Bool → Fin 3) {q : ℕ} (hq : q % 3 = 2)
    (hv : ∀ i, v (i, true) = v (i, false) ^ q)
    (hc : ∀ i, (c (i, true)).val + (c (i, false)).val = 2) :
    (∑ j, (((c j).val : ZMod 3) - 1) * toAdd (χ (v j))) =
      ∑ i, (1 - ((c (i, false)).val : ZMod 3)) * toAdd (χ (v (i, false))) := by
  have hq_cast : (q : ZMod 3) = 2 := by rw [← ZMod.natCast_mod q 3, hq]; rfl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : ((c (i, true)).val : ZMod 3) + ((c (i, false)).val : ZMod 3) = 2 := by
    rw [← Nat.cast_add, hc]
    rfl
  rw [Fintype.sum_bool, hv i, map_pow, toAdd_pow, nsmul_eq_mul, hq_cast,
    eq_sub_of_add_eq hsum]
  ring

#print axioms exists_plus_div_label
#print axioms conjugate_label_sum

end Andreev.Digits
