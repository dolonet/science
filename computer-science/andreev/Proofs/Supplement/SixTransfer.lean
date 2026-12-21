import SixZero
import SixFactors

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def ZeroExternal (a b : K) (w : Fin 3 → Fin 1024) (U : K[X]) : Prop :=
  Good a b U ∧
  (∀ t : Fin 3, firstValue a b U t =
    fval a (w t).val * siteProduct a b (kval a b t.val) (sixA.erase t.val)) ∧
  ∀ v, externalCheck a b U v = 0

/-- With the printed directions and weights, the entire normalized reading at zero
is x + a*y for arbitrary ten-bit symbols z,x,y. -/
theorem six_transfer (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    (card : Fintype.card K = 2^20) (w : Fin 3 → Fin 1024) :
    (∃! U, ZeroExternal a b w U) ∧
      ∀ U, ZeroExternal a b w U → cZero a b U = fval a (w 1).val + a * fval a (w 2).val := by
  let d (j : Fin 3) : Fin 1024 :=
    ⟨fm (w j).val (if j.val < 2 then 436 else 70), fm_lt _ (w j).isLt⟩
  have scale (t : Fin 3) : fval a (d t).val =
      fval a (w t).val * siteProduct a b (kval a b t.val) (sixA.erase t.val) := by
    rw [first_product a b ha hb]
    exact fval_fm a ha _ _ (w t).isLt
  obtain ⟨U,hu,he,hv⟩ := six_zero_full a b ha hb card d
  have hU : ZeroExternal a b w U :=
    ⟨hu.1,fun t => (hu.2.1 t).trans (scale t),he⟩
  have unique (V : K[X]) (h : ZeroExternal a b w V) : V = U := by
    apply (realizes_unique a b ha hb card d (fun _ => 0)).unique _ hu
    refine ⟨h.1, fun t => (h.2.1 t).trans (scale t).symm, fun t => ?_⟩
    rw [externalAt,h.2.2,map_zero]
  refine ⟨⟨U,hU,unique⟩,fun V h => ?_⟩
  have h1 : fval a 436 * fval a 630 * fval a 575 = 1 := by
    rw [← fval_fm a ha _ _ (by decide : 436 < 1024),
        ← fval_fm a ha _ _ (by decide : fm 436 630 < 1024), show fm (fm 436 630) 575 = 1 by decide]
    exact (fval_two_pow a 0 (by decide)).trans (pow_zero a)
  have h2 : fval a 70 * fval a 30 * fval a 575 = a := by
    rw [← fval_fm a ha _ _ (by decide : 70 < 1024),
        ← fval_fm a ha _ _ (by decide : fm 70 30 < 1024), show fm (fm 70 30) 575 = 2 by decide]
    exact (fval_two_pow a 1 (by decide)).trans (pow_one a)
  have e1 : fval a (d 1).val = fval a (w 1).val * fval a 436 := by
    rw [scale, first_product a b ha hb, if_pos (by decide : (1:Fin 3).val < 2)]
  have e2 : fval a (d 2).val = fval a (w 2).val * fval a 70 := by
    rw [scale, first_product a b ha hb, if_neg (by decide : ¬ (2:Fin 3).val < 2)]
  rw [unique V h, cZero, hv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (base_product a b ha hb),
    e1, e2, add_mul, mul_assoc (fval a (w 1).val) _ _, mul_assoc (fval a (w 1).val) _ _,
    mul_assoc (fval a (w 2).val) _ _, mul_assoc (fval a (w 2).val) _ _, h1, h2, mul_one, mul_comm _ a]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.six_transfer
