import SixExpand
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace Andreev.SixCheck

open scoped BigOperators

/-- Each column stores one bit from every lane. -/
structure TenPlane where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ
  b6 : ℕ
  b7 : ℕ
  b8 : ℕ
  b9 : ℕ

namespace TenPlane

def col (u : TenPlane) : ℕ → ℕ
  | 0 => u.b0
  | 1 => u.b1
  | 2 => u.b2
  | 3 => u.b3
  | 4 => u.b4
  | 5 => u.b5
  | 6 => u.b6
  | 7 => u.b7
  | 8 => u.b8
  | 9 => u.b9
  | _ => 0

def read (u : TenPlane) (i : ℕ) : ℕ :=
  Nat.bit (u.b0.testBit i) <| Nat.bit (u.b1.testBit i) <| Nat.bit (u.b2.testBit i) <|
  Nat.bit (u.b3.testBit i) <| Nat.bit (u.b4.testBit i) <| Nat.bit (u.b5.testBit i) <|
  Nat.bit (u.b6.testBit i) <| Nat.bit (u.b7.testBit i) <| Nat.bit (u.b8.testBit i) <|
  Nat.bit (u.b9.testBit i) 0

def zero : TenPlane := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (u v : TenPlane) : TenPlane :=
  ⟨u.b0 ^^^ v.b0, u.b1 ^^^ v.b1, u.b2 ^^^ v.b2, u.b3 ^^^ v.b3, u.b4 ^^^ v.b4,
   u.b5 ^^^ v.b5, u.b6 ^^^ v.b6, u.b7 ^^^ v.b7, u.b8 ^^^ v.b8, u.b9 ^^^ v.b9⟩

/-- Shift the coefficients by one and reduce the top coefficient using α^10 = α^3 + 1. -/
def xt (u : TenPlane) : TenPlane :=
  ⟨u.b9, u.b0, u.b1, u.b2 ^^^ u.b9, u.b3, u.b4, u.b5, u.b6, u.b7, u.b8⟩

def mask (u : TenPlane) (m : ℕ) : TenPlane :=
  ⟨u.b0 &&& m, u.b1 &&& m, u.b2 &&& m, u.b3 &&& m, u.b4 &&& m,
   u.b5 &&& m, u.b6 &&& m, u.b7 &&& m, u.b8 &&& m, u.b9 &&& m⟩

def mul (u v : TenPlane) : TenPlane :=
  let r9 := zero.xt.add (u.mask v.b9)
  let r8 := r9.xt.add (u.mask v.b8)
  let r7 := r8.xt.add (u.mask v.b7)
  let r6 := r7.xt.add (u.mask v.b6)
  let r5 := r6.xt.add (u.mask v.b5)
  let r4 := r5.xt.add (u.mask v.b4)
  let r3 := r4.xt.add (u.mask v.b3)
  let r2 := r3.xt.add (u.mask v.b2)
  let r1 := r2.xt.add (u.mask v.b1)
  r1.xt.add (u.mask v.b0)

theorem read_lt (u : TenPlane) (i : ℕ) : u.read i < 1024 := by
  change u.read i < 2 ^ 10
  simp only [read, Nat.bit_lt_two_pow_succ_iff]
  decide

private theorem col_high (u : TenPlane) {j : ℕ} (hj : 10 ≤ j) : u.col j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = 10 + k := ⟨j - 10, by omega⟩
  rw [Nat.add_comm]
  rfl

theorem read_bit (u : TenPlane) (i j : ℕ) : (u.read i).testBit j = (u.col j).testBit i := by
  by_cases hj : j < 10
  · interval_cases j <;> simp only [read, col, Nat.testBit_bit_succ, Nat.testBit_bit_zero]
  · have h := Nat.pow_le_pow_of_le_right Nat.zero_lt_two (by omega : 10 ≤ j)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (u.read_lt i) h), col_high u (by omega)]
    simp

theorem read_zero (i : ℕ) : zero.read i = 0 := by
  simp [read, zero]

theorem read_add (u v : TenPlane) (i : ℕ) :
    (u.add v).read i = u.read i ^^^ v.read i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [read_bit, Nat.testBit_xor]
  by_cases hj : j < 10
  · interval_cases j <;> exact Nat.testBit_xor _ _ _
  · simp [col_high _ (by omega : 10 ≤ j)]

theorem read_mask (u : TenPlane) (m i : ℕ) :
    (u.mask m).read i = if m.testBit i then u.read i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h : (u.mask m).col j = u.col j &&& m := by
    by_cases hj : j < 10
    · interval_cases j <;> rfl
    · simp [col_high _ (by omega : 10 ≤ j)]
  rw [read_bit, h, Nat.testBit_land]
  cases hm : m.testBit i <;>
    simp only [hm, Bool.and_true, Bool.and_false, Bool.false_eq_true, if_false, if_true,
      Nat.zero_testBit, read_bit]

variable {K : Type*} [Field K]

private def coeff (b : Bool) : K := if b then 1 else 0

private theorem coeff_mul (b : Bool) (x : K) :
    coeff b * x = if b then x else 0 := by
  cases b <;> simp [coeff]

private theorem coeff_xor [CharP K 2] (b c : Bool) :
    coeff (Bool.xor b c) = (coeff b + coeff c : K) := by
  cases b <;> cases c <;> simp [coeff, Bool.xor]

private theorem fval_read (a : K) (u : TenPlane) (i : ℕ) :
    fval a (u.read i) = ∑ j in Finset.range 10, coeff ((u.col j).testBit i) * a ^ j := by
  simp only [fval, read_bit, coeff_mul]

theorem fval_add [CharP K 2] (a : K) (u v : TenPlane) (i : ℕ) :
    fval a ((u.add v).read i) = fval a (u.read i) + fval a (v.read i) := by
  rw [read_add, fval_xor]

theorem fval_xt [CharP K 2] (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (u : TenPlane) (i : ℕ) :
    fval a (u.xt.read i) = a * fval a (u.read i) := by
  simp only [fval_read, Finset.sum_range_succ, Finset.sum_range_zero, col, xt, zero_add,
    Nat.testBit_xor, coeff_xor]
  linear_combination -(coeff (u.b9.testBit i) : K) * ha

theorem fval_mask (a : K) (u : TenPlane) (m i : ℕ) :
    fval a ((u.mask m).read i) = if m.testBit i then fval a (u.read i) else 0 := by
  rw [read_mask]
  cases h : m.testBit i <;> simp [h]

theorem fval_mul [CharP K 2] (a : K) (ha : a ^ 10 = a ^ 3 + 1)
    (u v : TenPlane) (i : ℕ) :
    fval a ((u.mul v).read i) = fval a (u.read i) * fval a (v.read i) := by
  simp only [mul, fval_add, fval_xt a ha, fval_mask, read_zero, fval_zero, mul_zero, zero_add]
  simp only [← coeff_mul]
  rw [fval_read a v i]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, col, zero_add]
  ring

end TenPlane

end Andreev.SixCheck

#print axioms Andreev.SixCheck.TenPlane.read_lt
#print axioms Andreev.SixCheck.TenPlane.read_bit
#print axioms Andreev.SixCheck.TenPlane.read_zero
#print axioms Andreev.SixCheck.TenPlane.read_add
#print axioms Andreev.SixCheck.TenPlane.read_mask
#print axioms Andreev.SixCheck.TenPlane.fval_add
#print axioms Andreev.SixCheck.TenPlane.fval_xt
#print axioms Andreev.SixCheck.TenPlane.fval_mask
#print axioms Andreev.SixCheck.TenPlane.fval_mul
