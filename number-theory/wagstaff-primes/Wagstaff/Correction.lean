module

public import Mathlib.Data.Nat.Prime.Basic
public import Wagstaff.Chua

namespace Wagstaff

/-- All input checks for the counterexample at 1387. The two prime
divisors of 18 have respective witnesses 18 and 2. -/
public theorem counterexample :
    ¬ Nat.Prime 1387 ∧ 1387 = 19 * 73 ∧ 1387 - 1 = 18 * 77 ∧
    18 = 2 * 3^2 ∧ Nat.gcd 18 77 = 1 ∧ 1387 < 18^3 ∧
    18^1386 % 1387 = 1 ∧ Nat.gcd (18^(1386/2) - 1) 1387 = 1 ∧
    2^1386 % 1387 = 1 ∧ Nat.gcd (2^(1386/3) - 1) 1387 = 1 ∧
    (1386 % 18)^2 < 8 * (1386 / 18) ∧
    8 * (1386 / 18) - (1386 % 18)^2 = 616 ∧
    (77 % 18)^2 = 3^2 + 4 * (77 / 18) ∧
    (77 % 36)^2 = 3^2 + 8 * (77 / 36) := by
  decide +kernel

/-- Even quotient in the archived division makes the two discriminants
identical. No statement about arbitrary shortened lists is needed. -/
public theorem evenQuotient {R F : ℕ} (hF : 0 < F) (ht : Even (R / F)) :
    R % (2 * F) = R % F ∧ 2 * (R / (2 * F)) = R / F := by
  obtain ⟨u, hu⟩ := ht
  have he : R = 2 * F * u + R % F := by
    have := Nat.div_add_mod R F
    rw [hu, Nat.mul_add] at this
    rw [Nat.mul_assoc, Nat.two_mul]
    exact this.symm
  have hr : R % F < 2 * F := by have := Nat.mod_lt R hF; omega
  constructor
  · conv_lhs => rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · conv_lhs => rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    omega

/-- The extra base from the errata follows by cubing the identity for 3. -/
public theorem chua_ninety_nine {Q : ℕ} [Fact Q.Prime] (hQ : Q % 8 = 3)
    {A : Type*} [CommRing A] [Algebra (ZMod Q) A] (t : A) (ht : t ^ 2 = 2) :
    (99 + 70 * t) ^ ((Q + 1) / 2) = -1 := by
  have hc : 99 + 70*t = (3 + 2*t)^3 := by
    calc
      _ = 27 + 54*t + 36*t^2 + 8*t^2*t := by rw [ht]; ring
      _ = _ := by ring
  rw [hc, ← pow_mul, mul_comm 3, pow_mul, chua_three hQ t ht]
  ring

end Wagstaff
