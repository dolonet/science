import SixAbsolute

namespace Andreev.SixCheck

variable {K : Type*} [Field K] [CharP K 2]

variable [Fintype K] (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
  (hb : b ^ 2 + b = a ^ 7) (card : Fintype.card K = 2 ^ 20)

/-- The low and high readings reconstruct the original element. -/
theorem parts_eq (v : K) : v = lowPart b v + b * highPart v := by
  obtain ⟨i, rfl⟩ := (kval_bijective a b ha hb card).surjective v
  rw [kval_low a b ha hb, show highPart (kval a b i.val) = fval a (i.val / 1024) from
    kval_high a b ha hb i.val]
  rfl

/-- The ten dual trace readings characterize the high word. -/
theorem high_bits (v : K) (t : ℕ) (ht : t < 1024) :
    (∀ j : Fin 10, tr10 (fval a (eta j.val) * highPart v) = liftBit (wt t j.val)) ↔
      highPart v = fval a t := by
  have trace_bit (j : Fin 10) (x : ℕ) :
      tr10 (fval a (eta j.val) * fval a x) = liftBit (wt x j.val) := by
    rw [tr10_eta_fval a ha _ j.isLt]
    cases h : x.testBit j.val <;> simp [wt, h]
  obtain ⟨i, rfl⟩ := (kval_bijective a b ha hb card).surjective v
  rw [show highPart (kval a b i.val) = fval a (i.val / 1024) from kval_high a b ha hb i.val]
  constructor
  · intro h
    have hi : i.val / 1024 < 1024 := by have := i.isLt; omega
    congr 1
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 10
    · have hbit := h ⟨j, hj⟩
      rw [trace_bit] at hbit
      change liftBit (wt (i.val / 1024) j) = (liftBit (wt t j) : K) at hbit
      cases hleft : (i.val / 1024).testBit j <;> cases hright : t.testBit j <;>
        simp_all [wt]
    · have hpow : 1024 ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
      rw [Nat.testBit_eq_false_of_lt (hi.trans_le hpow),
        Nat.testBit_eq_false_of_lt (ht.trans_le hpow)]
  · intro h j
    rw [h, trace_bit]

/-- Multiplication by a base-field word commutes with the high reading. -/
theorem high_base (v : K) (t : ℕ) :
    highPart (fval a t * v) = fval a t * highPart v := by
  rw [highPart, mul_pow, fval_pow a ha, ← mul_add, highPart]

/-- When the low reading vanishes, division by the second basis element gives the high reading. -/
theorem high_of_low_zero (v : K) (hv : lowPart b v = 0) : highPart v = v / b := by
  have hpow := beta_pow a b ha hb
  have hbne : b ≠ 0 := by
    intro h
    simp [h] at hpow
  apply (eq_div_iff hbne).2
  calc
    highPart v * b = b * highPart v := mul_comm _ _
    _ = v := by simpa only [hv, zero_add] using (parts_eq a b ha hb card v).symm

/-- The high reading vanishes exactly on the Frobenius-fixed subfield. -/
theorem high_zero_iff (v : K) : highPart v = 0 ↔ v ^ 1024 = v := by
  rw [highPart, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

end Andreev.SixCheck

#print axioms Andreev.SixCheck.parts_eq
#print axioms Andreev.SixCheck.high_bits
#print axioms Andreev.SixCheck.high_base
#print axioms Andreev.SixCheck.high_of_low_zero
#print axioms Andreev.SixCheck.high_zero_iff
