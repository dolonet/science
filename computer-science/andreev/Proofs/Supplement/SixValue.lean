import SixFunctional

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K]

noncomputable def auxValue (a b : K) (U : K[X]) (t : Fin 57) :=
  rootAt U (kval a b (auxSite t.val)) / direction a b t

noncomputable def firstValue (a b : K) (U : K[X]) (t : Fin 3) :=
  lowPart b (rootAt U (kval a b t.val))

noncomputable def extraValue (a b : K) (U : K[X]) (t : Fin 2) :=
  highPart (rootAt U (kval a b (1+t.val)))

noncomputable def cZero (a b : K) (U : K[X]) :=
  highPart (rootAt U 0) / siteProduct a b 0 sixB

def selected (t : Fin 1180) : ℕ := if t.val < 1179 then t.val else 1180

variable [CharP K 2] [Fintype K] (a b : K)
  (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (card : Fintype.card K = 2^20)
  (U : K[X])

theorem cZero_of_first_zero (h : firstValue a b U 0 = 0) :
    cZero a b U = rootAt U 0 / (b * siteProduct a b 0 sixB) := by
  change lowPart b (rootAt U (kval a b 0)) = 0 at h
  rw [kval_zero] at h
  rw [cZero, high_of_low_zero a b ha hb card _ h, div_div]

theorem functional_aux (t : Fin 57) (j : Fin 10) :
    sixFunctional a b U (10*t.val+j.val) =
      digitTrace a (highPart (auxValue a b U t)) j.val := by
  have sm : 10*t.val+j.val < 570 := by omega
  simp only [sixFunctional,sixSite,internalFactor, if_pos sm,
    if_pos (show 10*t.val+j.val < 620 ∨ 1800 ≤ 10*t.val+j.val ∧ 10*t.val+j.val < 1806 from Or.inl (by omega)),
    show (10*t.val+j.val) / 10 = t.val by omega,
    show (10*t.val+j.val) % 10 = j.val by omega,auxValue,div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right (direction_mul_invDirection a b ha hb t)]
  rw [mul_comm]

theorem functional_first (t : Fin 3) (j : Fin 10) :
    sixFunctional a b U (570+10*t.val+j.val) =
      digitTrace a (firstValue a b U t) j.val := by
  let i := 570+10*t.val+j.val
  change sixFunctional a b U i = _
  have small : i < 620 ∨ 1800 ≤ i ∧ i < 1806 := Or.inl (by omega)
  simp only [sixFunctional, sixSite, internalFactor, if_pos small, if_neg (by omega : ¬ i < 570),
    if_pos (by omega : i < 600), show (i - 570)/10 = t.val by omega,
    show i % 10 = j.val by omega, kval_bar_beta, firstValue, lowPart]

theorem functional_extra (t : Fin 2) (j : Fin 10) :
    sixFunctional a b U (600+10*t.val+j.val) =
      digitTrace a (extraValue a b U t) j.val := by
  let i := 600+10*t.val+j.val
  change sixFunctional a b U i = _
  have small : i < 620 ∨ 1800 ≤ i ∧ i < 1806 := Or.inl (by omega)
  simp only [sixFunctional, sixSite, internalFactor, if_pos small, if_neg (by omega : ¬ i < 570),
    if_neg (by omega : ¬ i < 600), if_pos (by omega : i < 620), show (i-600)/10 = t.val by omega,
    show i%10 = j.val by omega, kval_one, one_mul, extraValue]

theorem functional_selected (t : Fin 1180) :
    sixFunctional a b U (620+t.val) = externalAt a b U (selected t) := by
  let i := 620+t.val
  change sixFunctional a b U i = _
  have big : ¬ (i < 620 ∨ 1800 ≤ i ∧ i < 1806) := by omega
  simp only [sixFunctional,sixSite,if_neg big,if_neg (by omega : ¬ i < 570),
    if_neg (by omega : ¬ i < 600),if_neg (by omega : ¬ i < 620),
    externalAt,selected,show i-620 = t.val by omega]
  by_cases h : t.val < 1179
  · rw [if_pos h,if_pos (by omega : i < 1799)]
  · rw [if_neg h,if_neg (by omega : ¬ i < 1799),if_pos (by omega : i = 1799)]

theorem functional_query (j : Fin 6) :
    sixFunctional a b U (1800+j.val) = digitTrace a (cZero a b U) j.val := by
  let i := 1800+j.val
  change sixFunctional a b U i = _
  have active : i < 620 ∨ 1800 ≤ i ∧ i < 1806 := Or.inr (by omega)
  simp only [sixFunctional,sixSite,internalFactor,if_pos active, if_neg (by omega : ¬ i < 570),
    if_neg (by omega : ¬ i < 600), if_neg (by omega : ¬ i < 620),
    if_neg (by omega : ¬ i < 1799),if_neg (by omega : ¬ i = 1799),
    if_pos (by omega : i < 1806),show i%10 = j.val by omega,kval_zero,
    kval_small a b (by decide : 575 < 1024), high_base a ha,cZero,div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right (base_product a b ha hb)]
  rw [mul_comm]

theorem functional_last : sixFunctional a b U 1806 = externalAt a b U 1179 := rfl

#print axioms cZero_of_first_zero
#print axioms functional_aux
#print axioms functional_first
#print axioms functional_extra
#print axioms functional_selected
#print axioms functional_query
#print axioms functional_last

end Andreev.SixCheck
