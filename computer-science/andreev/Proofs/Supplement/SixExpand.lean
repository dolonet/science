import SixBits
import Mathlib.Tactic.Ring

namespace Andreev.SixCheck

variable {K : Type*} [Field K]

theorem kval_pair (a b : K) {x : ℕ} (hx : x < 1024) (y : ℕ) :
    kval a b (pair x y) = fval a x + b * fval a y := by
  unfold kval pair
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _
    (by decide : 0 < 1024), Nat.div_eq_of_lt hx, zero_add]

theorem kval_zero (a b : K) : kval a b 0 = 0 := by simp [kval]

theorem kval_one (a b : K) : kval a b 1 = 1 := by
  have one : fval a 1 = 1 := by simpa using fval_two_pow a 0 (by decide)
  simp [kval,one]

theorem km_lt {x : ℕ} (hx : x < 1048576) (y : ℕ) : km x y < 1048576 := by
  have h := Nat.mod_lt x (by decide : 0 < 1024)
  have g : x / 1024 < 1024 := by omega
  have left := xor_lt (fm_lt (y%1024) h) (fm_lt 128 (fm_lt (y/1024) g))
  have right := xor_lt (fm_lt ((y%1024) ^^^ (y/1024)) (xor_lt h g)) (fm_lt (y%1024) h)
  dsimp only [km, pair]
  omega

variable [CharP K 2]

theorem kval_xor (a b : K) (x y : ℕ) :
    kval a b (x ^^^ y) = kval a b x + kval a b y := by
  have low : (x ^^^ y) % 1024 = (x%1024) ^^^ (y%1024) := by
    change (x ^^^ y) % 2^10 = (x%2^10) ^^^ (y%2^10)
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor]
    cases decide (i < 10) <;> simp
  have high : (x ^^^ y) / 1024 = (x/1024) ^^^ (y/1024) := by
    change (x ^^^ y) / 2^10 = (x/2^10) ^^^ (y/2^10)
    simp only [← Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor]
  simp only [kval,low,high,fval_xor]
  ring

theorem kval_km (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    {x : ℕ} (hx : x < 1048576) (y : ℕ) :
    kval a b (km x y) = kval a b x * kval a b y := by
  have h := Nat.mod_lt x (by decide : 0 < 1024)
  have g : x / 1024 < 1024 := by omega
  have left := xor_lt (fm_lt (y%1024) h) (fm_lt 128 (fm_lt (y/1024) g))
  have val : fval a 128 = a^7 := fval_two_pow a 7 (by decide)
  dsimp only [km]
  rw [kval_pair a b left, fval_xor,fval_xor, fval_fm a ha _ _ h,
    fval_fm a ha _ _ (fm_lt _ g), fval_fm a ha _ _ g,
    fval_fm a ha _ _ (xor_lt h g), fval_xor, fval_xor, val, ← hb]
  have two : (2:K) = 0 := by simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1:K)
  unfold kval
  ring_nf
  simp only [two,zero_mul,mul_zero,add_zero,zero_add]

#print axioms kval_pair
#print axioms kval_zero
#print axioms kval_one
#print axioms km_lt
#print axioms kval_xor
#print axioms kval_km

end Andreev.SixCheck
