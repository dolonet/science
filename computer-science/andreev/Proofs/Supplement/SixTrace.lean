import SixWords
import SixBits
import SixRoots

namespace Andreev.SixCheck

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

/-- Sum of the first ten iterates of the characteristic-two Frobenius. -/
def tr10 (z : K) : K :=
  ∑ i in Finset.range 10, z ^ (2 ^ i)

theorem tr10_add (x y : K) : tr10 (x + y) = tr10 x + tr10 y := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [tr10, add_pow_char_pow K (p := 2), Finset.sum_add_distrib]

private theorem tr10_zero : tr10 (0 : K) = 0 := by
  unfold tr10
  apply Finset.sum_eq_zero
  intro i _
  exact zero_pow (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))

private theorem tr10_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    tr10 (∑ i in s, f i) = ∑ i in s, tr10 (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [tr10_zero]
  · intro i s hi ih
    simp only [Finset.sum_insert hi, tr10_add, ih]

-- The iterates are evaluated by successive squaring of ten-bit words.
private def traceWord : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x ^^^ traceWord n (fm x x)

private theorem fval_traceWord (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (n : ℕ) (x : ℕ) (hx : x < 1024) :
    fval a (traceWord n x) = ∑ i in Finset.range n, fval a x ^ (2 ^ i) := by
  induction n generalizing x with
  | zero => simp [traceWord]
  | succ n ih =>
    rw [traceWord, fval_xor, ih _ (fm_lt x hx), fval_fm a ha x x hx,
      ← pow_two, Finset.sum_range_succ']
    rw [pow_zero, pow_one, add_comm (fval a x)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, pow_succ']

private theorem traceWord_basis (i : Fin 10) :
    traceWord 10 (2 ^ i.val) = if i.val = 7 then 1 else 0 := by
  revert i
  decide

private theorem tr10_basis (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (i : ℕ) (hi : i < 10) : tr10 (a ^ i) = if i = 7 then 1 else 0 := by
  have hlt : 2 ^ i < 1024 := by
    change 2 ^ i < (2 : ℕ) ^ 10
    exact pow_lt_pow_right (by decide) hi
  rw [← fval_two_pow a i hi, tr10, ← fval_traceWord a ha 10 _ hlt,
    traceWord_basis ⟨i, hi⟩]
  have h1 : fval a 1 = 1 := by
    simpa using fval_two_pow a 0 (by decide)
  by_cases h : i = 7 <;> simp [h, h1]

/-- The trace extracts coordinate seven from a polynomial-coordinate word. -/
theorem tr10_fval (a : K) (ha : a ^ 10 = a ^ 3 + 1) (x : ℕ) :
    tr10 (fval a x) = if x.testBit 7 then 1 else 0 := by
  rw [fval, tr10_sum, Finset.sum_eq_single 7]
  · split <;> simp [tr10_basis a ha 7 (by decide), tr10_zero]
  · intro i hi hne
    split <;> simp [tr10_basis a ha i (Finset.mem_range.mp hi), hne, tr10_zero]
  · simp

/-- Polynomial-coordinate words for the trace-dual basis in order. -/
def eta (j : ℕ) : ℕ :=
  [129, 580, 290, 16, 8, 4, 2, 1, 516, 258].getD j 0

private theorem eta_lt (j : Fin 10) : eta j.val < 1024 := by
  revert j
  decide

private theorem eta_pair_bit (j i : Fin 10) :
    (fm (eta j.val) (2 ^ i.val)).testBit 7 = decide (i.val = j.val) := by
  revert j i
  decide

private theorem tr10_eta_basis (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (j i : ℕ) (hj : j < 10) (hi : i < 10) :
    tr10 (fval a (eta j) * a ^ i) = if i = j then 1 else 0 := by
  rw [← fval_two_pow a i hi, ← fval_fm a ha _ _ (eta_lt ⟨j, hj⟩),
    tr10_fval a ha, eta_pair_bit ⟨j, hj⟩ ⟨i, hi⟩]
  simp

/-- Multiplication by the indexed dual element makes the trace read that bit. -/
theorem tr10_eta_fval (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (j : ℕ) (hj : j < 10) (x : ℕ) :
    tr10 (fval a (eta j) * fval a x) = if x.testBit j then 1 else 0 := by
  rw [show fval a x = ∑ i in Finset.range 10, (if x.testBit i then a ^ i else 0) from rfl,
    Finset.mul_sum, tr10_sum, Finset.sum_eq_single j]
  · split <;> simp [tr10_eta_basis a ha j j hj hj, tr10_zero]
  · intro i hi hne
    split <;> simp [tr10_eta_basis a ha j i hj (Finset.mem_range.mp hi), hne, tr10_zero]
  · simp [hj]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.tr10_add
#print axioms Andreev.SixCheck.tr10_fval
#print axioms Andreev.SixCheck.tr10_eta_fval
