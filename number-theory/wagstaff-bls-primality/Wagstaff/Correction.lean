module

public import Mathlib.Data.Nat.Prime.Basic

namespace Wagstaff

/-- All input checks for the counterexample in §1.2. The two prime
divisors of 18 have respective witnesses 18 and 2. -/
public theorem counterexample :
    ¬ Nat.Prime 1387 ∧ 1387 = 19 * 73 ∧ 1387 - 1 = 18 * 77 ∧
    18 = 2 * 3^2 ∧ Nat.gcd 18 77 = 1 ∧ 1387 < 18^3 ∧
    18^1386 % 1387 = 1 ∧ Nat.gcd (18^(1386/2) - 1) 1387 = 1 ∧
    2^1386 % 1387 = 1 ∧ Nat.gcd (2^(1386/3) - 1) 1387 = 1 ∧
    (1386 % 18)^2 < 8 * (1386 / 18) ∧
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

end Wagstaff
