module

public import Mathlib.FieldTheory.Finite.Basic

/-!
The relation defining a Wagstaff number supplies the factor `2 * p`
in the congruence for every prime divisor. The order of 4 modulo 9
excludes the exceptional divisor 3 without a Fermat hypothesis.
-/

@[expose] public section

namespace Wagstaff

private theorem two_pow_neg_one {p N m : ℕ} (heq : 3 * N = 2 ^ p + 1) (hd : m ∣ N) :
    (2 : ZMod m) ^ p = -1 := by
  have hz : ((2 ^ p + 1 : ℕ) : ZMod m) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ← heq]
    exact dvd_mul_of_dvd_right hd _
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem two_ne_zero {p N ℓ : ℕ} (hp : p.Prime) (heq : 3 * N = 2 ^ p + 1)
    (hl : ℓ.Prime) (hd : ℓ ∣ N) : (2 : ZMod ℓ) ≠ 0 := by
  let : Fact ℓ.Prime := ⟨hl⟩
  intro hz
  have h := two_pow_neg_one heq hd
  rw [hz, zero_pow hp.ne_zero] at h
  exact neg_ne_zero.mpr one_ne_zero h.symm

/-- If 3 divided N then 4^p would be 1 modulo 9, forcing 3 to divide p. -/
theorem three_not_dvd {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (heq : 3 * N = 2 ^ p + 1) : ¬ 3 ∣ N := by
  intro hd
  have h9 : 9 ∣ 2 ^ p + 1 := by
    rw [← heq]
    exact Nat.mul_dvd_mul_left 3 hd
  have hz : ((2 ^ p + 1 : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h9
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  have hpow : ((2 : ZMod 9) ^ 2) ^ p = 1 := by
    rw [pow_right_comm, eq_neg_of_add_eq_zero_left hz, neg_sq, one_pow]
  have hord : orderOf ((2 : ZMod 9) ^ 2) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have h3 : 3 ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  exact hp3.ne ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp h3)

/-- At every prime divisor the order of 2 is exactly twice the exponent. -/
theorem orderOf_two {p N ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (heq : 3 * N = 2 ^ p + 1)
    (hl : ℓ.Prime) (hd : ℓ ∣ N) : orderOf (2 : ZMod ℓ) = 2 * p := by
  let : Fact ℓ.Prime := ⟨hl⟩
  have hpow := two_pow_neg_one heq hd
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [mul_comm, pow_mul, hpow, neg_sq, one_pow]
  intro r hr hrdiv
  rcases hr.dvd_mul.mp hrdiv with h2 | hprime
  · obtain rfl := (Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp h2
    rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two, hpow]
    intro h
    apply two_ne_zero hp heq hl hd
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp h
  · obtain rfl := (Nat.dvd_prime_two_le hp hr.two_le).mp hprime
    rw [Nat.mul_div_cancel _ hr.pos]
    intro h
    -- Order dividing two would force ℓ to divide 4 - 1 = 3.
    have hfour : 2 ^ 2 ≡ 1 [MOD ℓ] := by
      rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hthree : ℓ ∣ 3 := hfour.symm.dvd'
    have he : ℓ = 3 := (Nat.dvd_prime_two_le Nat.prime_three hl.two_le).mp hthree
    exact three_not_dvd hp hp3 heq (he ▸ hd)

/-- The factor 2p in the certificate needs no additional gcd witness. -/
theorem two_mul_dvd_sub_one {p N ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (heq : 3 * N = 2 ^ p + 1)
    (hl : ℓ.Prime) (hd : ℓ ∣ N) : 2 * p ∣ ℓ - 1 := by
  let : Fact ℓ.Prime := ⟨hl⟩
  rw [← orderOf_two hp hp3 heq hl hd]
  exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero hp heq hl hd)

/-- For each additional factor q the base-2 gcd equals the entire number. -/
theorem base_two_gcd {p N q : ℕ} (heq : 3 * N = 2 ^ p + 1)
    (hd : 2 * p * q ∣ N - 1) : Nat.gcd (2 ^ ((N - 1) / q) - 1) N = N := by
  have hq : q ∣ N - 1 := (dvd_mul_left q (2 * p)).trans hd
  have hm : 2 * p ∣ (N - 1) / q :=
    (Nat.dvd_div_iff_mul_dvd hq).mpr (by rwa [mul_comm])
  have he : 2 ^ ((N - 1) / q) ≡ 1 [MOD N] := by
    obtain ⟨k, hk⟩ := hm
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hk, pow_mul, mul_comm 2 p, pow_mul, two_pow_neg_one heq (dvd_refl N),
      neg_sq, one_pow, one_pow]
  exact Nat.gcd_eq_right he.symm.dvd'

/-- Base 2 therefore fails the gcd test whenever the subject exceeds one. -/
theorem base_two_fails {p N q : ℕ} (hN : 1 < N) (heq : 3 * N = 2 ^ p + 1)
    (hd : 2 * p * q ∣ N - 1) : Nat.gcd (2 ^ ((N - 1) / q) - 1) N ≠ 1 := by
  rw [base_two_gcd heq hd]
  exact hN.ne'

end Wagstaff
