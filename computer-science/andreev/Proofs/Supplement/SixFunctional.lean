import SixTraceEval
import SixParts
import SixInternal
import SixExternal

namespace Andreev.SixCheck

open Polynomial

variable {K : Type*} [Field K]

def rootAt (U : K[X]) (v : K) := (U.eval v) ^ (2^19)

def digitTrace (a z : K) (j : ℕ) := tr10 (fval a (eta j) * z)

noncomputable def externalCheck (a b : K) (U : K[X]) (v : K) :=
  absTr (U.eval v / siteProduct a b v sixT ^ 2)

noncomputable def externalAt (a b : K) (U : K[X]) (j : ℕ) :=
  externalCheck a b U (kval a b (externalSite j))

noncomputable def sixFunctional (a b : K) (U : K[X]) (i : ℕ) : K :=
  let v := kval a b (sixSite i)
  if i < 620 ∨ 1800 ≤ i ∧ i < 1806 then
    digitTrace a (highPart (kval a b (internalFactor i) * rootAt U v)) (i%10)
  else externalCheck a b U v

variable [CharP K 2] [Fintype K] (a b : K)
  (ha : a^10 = a^3+1) (hb : b^2 + b = a^7) (card : Fintype.card K = 2^20)

theorem rootAt_sq (U : K[X]) (v : K) : rootAt U v ^ 2 = U.eval v := by
  rw [rootAt, ← pow_mul, ← pow_succ, ← card, FiniteField.pow_card]

theorem kval_small {n : ℕ} (hn : n < 1024) : kval a b n = fval a n := by
  simp only [kval,Nat.mod_eq_of_lt hn,Nat.div_eq_of_lt hn,fval_zero,mul_zero,add_zero]

theorem kval_bar_beta : kval a b 1025 = b+1 := by
  have one : fval a 1 = 1 := by simpa using fval_two_pow a 0 (by decide)
  change fval a 1 + b * fval a 1 = b+1
  rw [one,mul_one,add_comm]

theorem eta_bound (j : ℕ) (hj : j < 10) : eta j < 1024 := by
  interval_cases j <;> decide

theorem functional_read (x : Fin (90*20) → ZMod 2) (i : ℕ) (hi : i < 1807) :
    sixFunctional a b (sixPolynomial a b x) i = liftBit (E (t := 7) sixStart x i) := by
  rw [six_trace_eval a b ha hb x i hi, siteWords_read_eq i hi]
  dsimp only [sixFunctional]
  split
  next h =>
    rw [internal_scale a b ha hb i h, absTr_sq_mul card, kval_small a b (eta_bound _ (by omega)),
      mul_comm (kval a b (internalFactor i)) (fval a _), mul_assoc, high_base a ha]
    rfl
  next h =>
    have cut : 620 ≤ i ∧ i < 1800 ∨ i = 1806 := by omega
    rw [externalCheck,div_eq_mul_inv,inv_eq_of_mul_eq_one_left (external_scale a b ha hb i cut),
      mul_comm]

#print axioms rootAt_sq
#print axioms kval_small
#print axioms kval_bar_beta
#print axioms eta_bound
#print axioms functional_read

end Andreev.SixCheck
