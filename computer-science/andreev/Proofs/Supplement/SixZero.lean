import SixSeed
import SixLift
import SixBlocks

namespace Andreev.SixCheck

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

private theorem sixSite_mem_of_lt (i : ℕ) (hi : i < 620) : sixSite i ∈ sixT := by
  unfold sixSite
  split
  next h => exact auxSite_mem_sixT ⟨i / 10, by omega⟩
  split
  · exact List.mem_append_left _ (List.mem_range.mpr (by omega))
  · exact List.mem_append_left _ (List.mem_range.mpr (by omega))

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def highReading : K →+ K where
  toFun := highPart
  map_zero' := by simp [highPart]
  map_add' x y := by
    change (x + y) ^ 1024 + (x + y) = (x ^ 1024 + x) + (y ^ 1024 + y)
    have hadd : (x + y) ^ 1024 = x ^ 1024 + y ^ 1024 :=
      add_pow_char_pow K (p := 2) (n := 10) x y
    rw [hadd, add_add_add_comm]

/-- Arbitrary first readings can be realized while all external checks vanish. -/
theorem six_zero_full (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    (card : Fintype.card K = 2^20) (d : Fin 3 → Fin 1024) :
    ∃ U : K[X], Realizes a b U d (fun _ => 0) ∧ (∀ v, externalCheck a b U v = 0) ∧
      highPart (rootAt U 0) = fval a (d 1).val * fval a 630 + fval a (d 2).val * fval a 30 := by
  classical
  choose seed hdegree values hseed using six_seed_values a b ha hb
  let Z := ∑ j : Fin 3, C (fval a (d j).val) * seed j
  have hZ : Z.degree < 30 := by
    apply (degree_sum_le _ _).trans_lt
    apply lt_of_le_of_lt (Finset.sup_le_iff.mpr _) (show (29 : WithBot ℕ) < 30 by decide)
    intro j _
    have hd : (seed j).degree ≤ (29 : WithBot ℕ) := Order.le_of_lt_succ (hdegree j)
    simpa only [zero_add] using degree_mul_le_of_le degree_C_le hd
  obtain ⟨U, hU, hroot, hext⟩ := six_lift a b card Z hZ
  have hread (i : ℕ) (hi : i < 620) :
      sixFunctional a b U i =
        digitTrace a (∑ j : Fin 3,
          if 570 + 10*j.val ≤ i ∧ i < 580 + 10*j.val then fval a (d j).val else 0)
          (i % 10) := by
    rw [sixFunctional, if_pos (Or.inl hi), hroot _ (sixSite_mem_of_lt i hi)]
    congr 1
    simp only [Z, eval_finset_sum, eval_mul, eval_C, Finset.mul_sum]
    change highReading (∑ j : Fin 3,
      kval a b (internalFactor i) * (fval a (d j).val * (seed j).eval _)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change highPart (_ * (_ * _)) = _
    rw [mul_left_comm, high_base a ha, hseed j i hi]
    split <;> simp
  have eval0 : highPart (rootAt U 0) =
      fval a (d 1).val * fval a 630 + fval a (d 2).val * fval a 30 := by
    have hz := hroot 0 (by decide)
    rw [kval_zero] at hz
    rw [hz]
    simp only [Z, eval_finset_sum, eval_mul, eval_C]
    change highReading (∑ j : Fin 3, fval a (d j).val * (seed j).eval 0) = _
    rw [map_sum]
    have term (j : Fin 3) : highReading (fval a (d j).val * (seed j).eval 0) =
        fval a (d j).val * fval a (if j.val = 0 then 0 else if j.val = 1 then 630 else 30) := by
      change highPart _ = _
      rw [high_base a ha,values]
    simp only [term, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change fval a (d 0).val * fval a 0 +
      (fval a (d 1).val * fval a 630 + fval a (d 2).val * fval a 30) = _
    rw [fval_zero,mul_zero,zero_add]
  refine ⟨U, (encoded_iff a b ha hb card U d _).mp ⟨hU, ?_⟩, hext, eval0⟩
  intro i
  by_cases hi : i.val < 620
  · rw [hread i.val hi]
    by_cases hfirst : 570 ≤ i.val ∧ i.val < 600
    · let t : Fin 3 := ⟨(i.val - 570) / 10, by omega⟩
      have hmask (j : Fin 3) : (570 + 10*j.val ≤ i.val ∧ i.val < 580 + 10*j.val) ↔ j = t := by
        rw [Fin.ext_iff]
        dsimp only [t]
        omega
      simp only [hmask, Finset.sum_ite_eq', Finset.mem_univ, if_true, digitTrace,
        tr10_eta_fval a ha _ (by omega : i.val % 10 < 10),
        joinBits, if_neg (by omega : ¬ i.val < 570), dif_pos hfirst.2]
      change (if (d t).val.testBit (i.val % 10) then (1 : K) else 0) =
        liftBit (wt (d t).val (i.val % 10))
      unfold wt
      split <;> simp [*]
    · have hmask (j : Fin 3) : ¬ (570 + 10*j.val ≤ i.val ∧ i.val < 580 + 10*j.val) := by
        have := j.isLt
        omega
      have hzero : joinBits d (fun _ => 0) i.val = 0 := by
        by_cases hlow : i.val < 570
        · simp only [joinBits, if_pos hlow]
        · simp only [joinBits, if_neg hlow, dif_neg (by omega : ¬ i.val < 600), if_pos hi]
      simp only [hmask, if_false, Finset.sum_const_zero, hzero, map_zero]
      simpa only [digitTrace, fval_zero, Nat.zero_testBit, Bool.false_eq_true, if_false]
        using tr10_eta_fval a ha _ (by omega : i.val % 10 < 10) 0
  · have hbig : ¬ (i.val < 620 ∨ 1800 ≤ i.val ∧ i.val < 1806) := by
      have := i.isLt
      omega
    rw [sixFunctional, if_neg hbig, hext]
    simp only [joinBits, if_neg (by omega : ¬ i.val < 570), dif_neg (by omega : ¬ i.val < 600),
      if_neg hi, dif_pos i.isLt, map_zero]

/-- Arbitrary first readings can be realized while all external checks vanish. -/
theorem six_zero (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    (card : Fintype.card K = 2^20) (d : Fin 3 → Fin 1024) :
    ∃ U : K[X], Realizes a b U d (fun _ => 0) ∧ ∀ v, externalCheck a b U v = 0 := by
  obtain ⟨U,hU,he,_⟩ := six_zero_full a b ha hb card d
  exact ⟨U,hU,he⟩

end Andreev.SixCheck

#print axioms Andreev.SixCheck.six_zero
