import SixWords
import Mathlib.Algebra.CharP.Two

namespace Andreev.SixCheck

open scoped BigOperators

variable {K : Type*} [Field K]

@[simp] theorem fval_zero (a : K) : fval a 0 = 0 := by
  simp [fval]

theorem fval_two_pow (a : K) (i : ℕ) (hi : i < 10) :
    fval a (2 ^ i) = a ^ i := by
  unfold fval
  rw [Finset.sum_eq_single i]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj
    simp [Nat.testBit_two_pow_of_ne (Ne.symm hj)]
  · simp [hi]

theorem xor_lt {x y : ℕ} (hx : x < 1024) (hy : y < 1024) :
    x ^^^ y < 1024 :=
  Nat.xor_lt_two_pow (n := 10) hx hy

theorem fval_xor [CharP K 2] (a : K) (x y : ℕ) :
    fval a (x ^^^ y) = fval a x + fval a y := by
  unfold fval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx, hy, Bool.xor]

private def evalPrefix (a : K) (n x : ℕ) : K :=
  ∑ i in Finset.range n, if x.testBit i then a ^ i else 0

private theorem evalPrefix_low (a : K) (n x : ℕ) :
    evalPrefix a (n + 1) x = a * evalPrefix a n (x / 2) + (if x % 2 = 0 then 0 else 1) := by
  unfold evalPrefix
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_succ, pow_succ']
    split <;> simp_all
  · rw [Nat.testBit_zero]
    have h : x % 2 = 1 ↔ ¬ x % 2 = 0 := by omega
    by_cases hz : x % 2 = 0 <;> simp [h, hz]

private theorem evalPrefix_mod (a : K) (n x : ℕ) :
    evalPrefix a n (x % 2 ^ n) = evalPrefix a n x := by
  unfold evalPrefix
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]

private theorem fval_high (a : K) (x : ℕ) (hx : x < 1024) :
    fval a x = evalPrefix a 9 x + (if x < 512 then 0 else a ^ 9) := by
  change evalPrefix a (9 + 1) x = _
  unfold evalPrefix
  rw [Finset.sum_range_succ]
  congr 1
  rw [Nat.testBit_to_div_mod]
  have h : x / 2 ^ 9 % 2 = 1 ↔ ¬ x < 512 := by
    change x / 512 % 2 = 1 ↔ _
    omega
  simp only [h, decide_eq_true_eq]
  by_cases hs : x < 512 <;> simp [hs]

private theorem fval_double (a : K) (x : ℕ) :
    fval a (2 * x) = a * evalPrefix a 9 x := by
  change evalPrefix a (9 + 1) (2 * x) = _
  rw [evalPrefix_low]
  have hdiv : 2 * x / 2 = x := by omega
  have hmod : 2 * x % 2 = 0 := by omega
  rw [hdiv, hmod, if_pos rfl, add_zero]

theorem xt_lt {x : ℕ} (hx : x < 1024) : xt x < 1024 := by
  unfold xt
  split
  · omega
  · apply xor_lt <;> omega

theorem fval_xt [CharP K 2] (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    {x : ℕ} (hx : x < 1024) : fval a (xt x) = a * fval a x := by
  have hval : fval a 9 = a ^ 3 + 1 := by
    change fval a (2 ^ 3 ^^^ 2 ^ 0) = _
    rw [fval_xor, fval_two_pow a 3 (by decide), fval_two_pow a 0 (by decide), pow_zero]
  rw [xt, fval_high a x hx]
  by_cases h : x < 512
  · rw [if_pos h, if_pos h, add_zero, fval_double]
  · have hs : 2 * x - 1024 = 2 * (x % 512) := by omega
    rw [if_neg h, if_neg h, hs, fval_xor, hval, fval_double]
    rw [show (512 : ℕ) = 2 ^ 9 by decide, evalPrefix_mod, mul_add, ← pow_succ', ha]

private theorem fmLoop_lt (n : ℕ) {x y : ℕ} (hx : x < 1024) :
    fmLoop n x y < 1024 := by
  induction n generalizing x y with
  | zero => change 0 < 1024; decide
  | succ n ih =>
    rw [fmLoop]
    split
    · change 0 < 1024; decide
    · have htail := ih (y := y / 2) (xt_lt hx)
      split
      · exact htail
      · exact xor_lt hx htail

theorem fm_lt {x : ℕ} (y : ℕ) (hx : x < 1024) : fm x y < 1024 :=
  fmLoop_lt 10 hx

private theorem fval_fmLoop [CharP K 2] (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (n : ℕ) (x y : ℕ) (hx : x < 1024) :
    fval a (fmLoop n x y) = fval a x * evalPrefix a n y := by
  induction n generalizing x y with
  | zero => simp [fmLoop, evalPrefix]
  | succ n ih =>
    by_cases hy : y = 0
    · subst y
      simp [fmLoop, evalPrefix]
    · rw [fmLoop, if_neg hy, evalPrefix_low, mul_add]
      have htail := ih (xt x) (y / 2) (xt_lt hx)
      rw [fval_xt a ha hx, mul_comm a (fval a x), mul_assoc] at htail
      by_cases h : y % 2 = 0
      · simp [h, htail]
      · simp [h, fval_xor, htail, add_comm]

theorem fval_fm [CharP K 2] (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (x y : ℕ) (hx : x < 1024) : fval a (fm x y) = fval a x * fval a y :=
  fval_fmLoop a ha 10 x y hx

end Andreev.SixCheck

#print axioms Andreev.SixCheck.fval_zero
#print axioms Andreev.SixCheck.fval_two_pow
#print axioms Andreev.SixCheck.xor_lt
#print axioms Andreev.SixCheck.fval_xor
#print axioms Andreev.SixCheck.xt_lt
#print axioms Andreev.SixCheck.fval_xt
#print axioms Andreev.SixCheck.fm_lt
#print axioms Andreev.SixCheck.fval_fm
