import SixTrace
import SixExpand

namespace Andreev.SixCheck

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

/-- Every evaluated low word is fixed by the tenth Frobenius iterate. -/
theorem fval_pow (a : K) (ha : a ^ 10 = a ^ 3 + 1) (x : ℕ) :
    (fval a x) ^ 1024 = fval a x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := iterateFrobenius K 2 10
  have hF : F a = a := alpha_pow_1024 a ha
  change F (fval a x) = fval a x
  unfold fval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp only [map_zero, map_pow, hF]

private theorem frobenius_telescope (b : K) (n : ℕ) :
    (∑ i in Finset.range n, (b ^ 2 + b) ^ (2 ^ i)) = b ^ (2 ^ n) + b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_pow_char_pow K (p := 2),
      ← pow_mul, ← pow_succ' (2 : ℕ) n]
    calc
      _ = (b ^ (2 ^ n) + b ^ (2 ^ n)) + (b ^ (2 ^ (n + 1)) + b) := by ac_rfl
      _ = _ := by simp

/-- The trace-one defining equation exchanges the two roots under Frobenius. -/
theorem beta_pow (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7) :
    b ^ 1024 = b + 1 := by
  have htrace : tr10 (a ^ 7) = 1 := by
    rw [← fval_two_pow a 7 (by decide), tr10_fval a ha]
    rfl
  have h : b ^ 1024 + b = 1 := (frobenius_telescope b 10).symm.trans (by
    change tr10 (b ^ 2 + b) = 1
    rw [hb, htrace])
  calc
    b ^ 1024 = (b ^ 1024 + b) + b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = b + 1 := by rw [h, add_comm]

/-- Adding the conjugate isolates the high word of a two-word coordinate. -/
theorem kval_high (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x : ℕ) : (kval a b x) ^ 1024 + kval a b x = fval a (x / 1024) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hadd (u v : K) : (u + v) ^ 1024 = u ^ 1024 + v ^ 1024 :=
    add_pow_char_pow K (p := 2) (n := 10) u v
  rw [kval, hadd, mul_pow, fval_pow a ha, fval_pow a ha, beta_pow a b ha hb,
    add_mul, one_mul]
  let lo := fval a (x % 1024)
  let hi := fval a (x / 1024)
  calc
    _ = (lo + lo) + (b * hi + b * hi) + hi := by
      change lo + (b * hi + hi) + (lo + b * hi) = _
      ac_rfl
    _ = _ := by simp

/-- The trace-dual basis distinguishes all ten-bit words. -/
theorem fval_inj (a : K) (ha : a ^ 10 = a ^ 3 + 1) {x y : ℕ}
    (hx : x < 1024) (hy : y < 1024) (h : fval a x = fval a y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have hbit := congrArg (fun z => tr10 (fval a (eta i) * z)) h
    simp only [tr10_eta_fval a ha i hi] at hbit
    cases hxbit : x.testBit i <;> cases hybit : y.testBit i <;> simp_all
  · have hpow : 1024 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le hpow),
      Nat.testBit_eq_false_of_lt (hy.trans_le hpow)]

/-- The high and low words uniquely determine a bounded two-word coordinate. -/
theorem kval_inj (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    {x y : ℕ} (hx : x < 1048576) (hy : y < 1048576)
    (h : kval a b x = kval a b y) : x = y := by
  have hhi : fval a (x / 1024) = fval a (y / 1024) := by
    rw [← kval_high a b ha hb x, ← kval_high a b ha hb y, h]
  have hdiv := fval_inj a ha (by omega) (by omega) hhi
  have hlo : fval a (x % 1024) = fval a (y % 1024) := by
    unfold kval at h
    rw [hdiv] at h
    exact add_right_cancel h
  have hmod := fval_inj a ha (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hlo
  omega

/-- The two-word numbering covers any field of the specified order. -/
theorem kval_bijective [Fintype K] (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (card : Fintype.card K = 2 ^ 20) :
    Function.Bijective (fun i : Fin 1048576 => kval a b i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro x y h
    exact Fin.ext (kval_inj a b ha hb x.isLt y.isLt h)
  · rw [Fintype.card_fin, card]
    rfl

end Andreev.SixCheck

#print axioms Andreev.SixCheck.fval_pow
#print axioms Andreev.SixCheck.beta_pow
#print axioms Andreev.SixCheck.kval_high
#print axioms Andreev.SixCheck.fval_inj
#print axioms Andreev.SixCheck.kval_inj
#print axioms Andreev.SixCheck.kval_bijective
