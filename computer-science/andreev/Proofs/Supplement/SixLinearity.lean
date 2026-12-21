import SixBlocks

namespace Andreev.SixCheck

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem pow1024_add (x y : K) :
    (x + y) ^ 1024 = x ^ 1024 + y ^ 1024 :=
  add_pow_char_pow K (p := 2) (n := 10) x y

private theorem rootAt_add (U V : K[X]) (v : K) :
    rootAt (U + V) v = rootAt U v + rootAt V v := by
  rw [rootAt, eval_add, add_pow_char_pow K (p := 2) (n := 19)]
  rfl

theorem good_zero (a b : K) : Good a b 0 := by
  simp [Good, auxValue, extraValue, highPart, rootAt]
  exact WithBot.bot_lt_coe (90 : ℕ)

theorem good_add (a b : K) {U V : K[X]} (hu : Good a b U) (hv : Good a b V) :
    Good a b (U + V) := by
  refine ⟨(degree_add_le U V).trans_lt (max_lt hu.1 hv.1), ?_, ?_⟩
  · intro t
    have hadd : auxValue a b (U + V) t = auxValue a b U t + auxValue a b V t := by
      simp only [auxValue, rootAt_add, add_div]
    rw [hadd, pow1024_add, hu.2.1 t, hv.2.1 t]
  · intro t
    have hadd : extraValue a b (U + V) t = extraValue a b U t + extraValue a b V t := by
      simp only [extraValue, highPart, rootAt_add, pow1024_add]
      ac_rfl
    rw [hadd, hu.2.2 t, hv.2.2 t, add_zero]

theorem good_sum {ι : Type*} (a b : K) (S : Finset ι) (U : ι → K[X])
    (h : ∀ i, Good a b (U i)) : Good a b (∑ i in S, U i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using good_zero a b
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact good_add a b (h i) ih

theorem external_add (a b : K) (U V : K[X]) (v : K) :
    externalCheck a b (U + V) v = externalCheck a b U v + externalCheck a b V v := by
  simp only [externalCheck, eval_add, add_div, absTr_add]

theorem external_sum {ι : Type*} (a b : K) (S : Finset ι) (U : ι → K[X]) (v : K) :
    externalCheck a b (∑ i in S, U i) v = ∑ i in S, externalCheck a b (U i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [externalCheck, absTr_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, external_add, ih]

theorem external_bit [Fintype K] (a b : K) (card : Fintype.card K = 2 ^ 20)
    (U : K[X]) (v : K) : ∃ t : ZMod 2, externalCheck a b U v = liftBit t := by
  let x := U.eval v / siteProduct a b v sixT ^ 2
  change ∃ t : ZMod 2, absTr x = liftBit t
  have hsq : absTr x ^ 2 = absTr x := by
    calc
      absTr x ^ 2 = absTr (x ^ 2) := by
        simp only [absTr_sum]
        change frobenius K 2 (∑ i in Finset.range 20, x ^ (2 ^ i)) = _
        rw [map_sum]
        simp only [frobenius_def, ← pow_mul, Nat.mul_comm]
      _ = absTr x := absTr_sq card x
  have hprod : absTr x * (absTr x - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, hsq, sub_self]
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using sub_eq_zero.mp h⟩

end Andreev.SixCheck

#print axioms Andreev.SixCheck.good_zero
#print axioms Andreev.SixCheck.good_add
#print axioms Andreev.SixCheck.good_sum
#print axioms Andreev.SixCheck.external_add
#print axioms Andreev.SixCheck.external_sum
#print axioms Andreev.SixCheck.external_bit
