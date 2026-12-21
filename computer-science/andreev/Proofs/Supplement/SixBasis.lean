import SixLinearity
import SixZero

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] (a b : K)
  (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (card : Fintype.card K = 2^20)

theorem selected_kernel {U : K[X]} (good : Good a b U)
    (h : ∀ t, externalAt a b U (selected t) = 0) (v : K) :
    externalCheck a b U v = 0 := by
  have first (t : Fin 3) : ∃ w : Fin 1024, firstValue a b U t = fval a w.val := by
    obtain ⟨i,hi⟩ := (kval_bijective a b ha hb card).surjective
      (rootAt U (kval a b t.val))
    refine ⟨⟨i.val%1024,by omega⟩,?_⟩
    rw [firstValue, ← hi]
    exact kval_low a b ha hb _
  choose d hd using first
  obtain ⟨V,hV,zero⟩ := six_zero a b ha hb card d
  have same := realizes_unique a b ha hb card d (fun _ => 0)
  have he : U = V := same.unique ⟨good,hd,fun t => by rw [h t,map_zero]⟩ hV
  rw [he,zero]

/-- Every binary vector occurs, even while the first readings are fixed to zero. -/
theorem selected_independent (e : Fin 1180 → ZMod 2) :
    ∃ U, Good a b U ∧ (∀ t, firstValue a b U t = 0) ∧
      ∀ t, externalAt a b U (selected t) = liftBit (e t) := by
  obtain ⟨U,⟨good,first,ext⟩,_⟩ := realizes_unique a b ha hb card (fun _ => 0) e
  exact ⟨U,good,fun t => (first t).trans (fval_zero a),ext⟩

/-- Each external check is a binary combination of the selected checks on the
whole constrained space, without prescribing the first readings. -/
theorem selected_span (v : K) :
    ∃ h : Fin 1180 → ZMod 2, ∀ U, Good a b U →
      externalCheck a b U v =
        ∑ t : Fin 1180, liftBit (h t) * externalAt a b U (selected t) := by
  classical
  have unit (t : Fin 1180) := selected_independent a b ha hb card (fun s => if t = s then 1 else 0)
  choose V hV using unit
  choose h hh using (fun t => external_bit a b card (V t) v)
  refine ⟨h,fun U good => ?_⟩
  let val (t : Fin 1180) := externalAt a b U (selected t)
  have bits (t : Fin 1180) : val t = 0 ∨ val t = 1 := by
    obtain ⟨r,hr⟩ := external_bit a b card U (kval a b (externalSite (selected t)))
    change val t = liftBit r at hr
    have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rw [hr]
    rcases hc r with rfl | rfl <;> simp
  let W (t : Fin 1180) := if val t = 1 then V t else 0
  have gw (t : Fin 1180) : Good a b (W t) := by
    dsimp only [W]
    split
    · exact (hV t).1
    · exact good_zero a b
  have lin (t : Fin 1180) (z : K) :
      externalCheck a b (W t) z = val t * externalCheck a b (V t) z := by
    dsimp only [W]
    rcases bits t with h0|h1
    · rw [h0, if_neg zero_ne_one,zero_mul]
      simp [externalCheck,absTr_zero]
    · rw [h1, if_pos rfl,one_mul]
  let S := ∑ t, W t
  have ge : Good a b (U+S) := good_add a b good (good_sum a b _ W gw)
  have ker (s : Fin 1180) : externalAt a b (U+S) (selected s) = 0 := by
    let z := kval a b (externalSite (selected s))
    change externalCheck a b (U+S) z = 0
    rw [external_add,show S = ∑ t, W t from rfl,external_sum]
    have read (t : Fin 1180) :
        externalCheck a b (V t) z = liftBit (if t = s then 1 else 0) := (hV t).2.2 s
    simp only [lin,read,apply_ite liftBit,map_zero,map_one,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ,if_true]
    exact CharTwo.add_self_eq_zero _
  have vanish := selected_kernel a b ha hb card ge ker v
  rw [external_add,show S = ∑ t, W t from rfl,external_sum] at vanish
  rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at vanish
  rw [vanish]
  apply Finset.sum_congr rfl
  intro t _
  rw [lin,hh,mul_comm]

#print axioms selected_kernel
#print axioms selected_independent
#print axioms selected_span

end Andreev.SixCheck
