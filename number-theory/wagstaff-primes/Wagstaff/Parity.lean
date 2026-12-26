module

public import Wagstaff.Basic
public import PrimeCert.Pocklington
import Wagstaff.Chua
import Wagstaff.Order
import PrimeCert.ForMathlib
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Wagstaff

/-- At a composite with prime factors congruent to 1 modulo F, the
coefficient of F² cannot be odd under the stated size and parity bounds. -/
public theorem prime_of_odd_digit {N F : ℕ} (hN : N % 4 = 3) (he : Even F)
    (bound : N < F ^ 3) (digit : N / F ^ 2 % 2 = 1)
    (prime : ∀ l : ℕ, l.Prime → l ∣ N → l ≡ 1 [MOD F]) : N.Prime := by
  have hF : 0 < F := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  have all := Nat.modEq_one_of_dvd_of_prime N F prime
  refine (Nat.prime_iff_not_exists_mul_eq' N).mpr ⟨by omega, ?_⟩
  rintro ⟨x, y, hx, _, hy, _, hxy⟩
  obtain ⟨a, rfl⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ x)).mp
    (all x (hxy ▸ dvd_mul_right _ _)).symm
  obtain ⟨b, rfl⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ y)).mp
    (all y (hxy ▸ dvd_mul_left _ _)).symm
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have expand : N = F ^ 2 * (a*b) + (F * (a+b) + 1) := by rw [← hxy]; ring
  have small : a*b < F := by
    apply Nat.lt_of_mul_lt_mul_left (a := F^2)
    rw [expand] at bound
    nlinarith only [bound, Nat.zero_le (F*(a+b))]
  have odd : Odd (a+b) := by
    rw [← Nat.not_even_iff_odd]
    intro hs
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp he
    obtain ⟨v, hv⟩ := even_iff_exists_two_mul.mp hs
    have : N = 4 * (u^2*(a*b) + u*v) + 1 := by rw [expand, hu, hv]; ring
    omega
  have prod : Even (a*b) := by
    rw [Nat.even_mul]
    rw [Nat.odd_add, ← Nat.not_even_iff_odd] at odd
    exact (em (Even a)).imp id odd.mp
  have sum : a+b < F := by
    have : a+b ≤ a*b+1 := by nlinarith
    have ne : a+b ≠ F := fun h => (Nat.not_even_iff_odd.mpr odd) (h.symm ▸ he)
    omega
  have low : F*(a+b)+1 < F^2 := by
    have h2 : 2 ≤ F := by rw [Nat.even_iff] at he; omega
    nlinarith only [Nat.mul_le_mul_left F sum, h2]
  rw [expand, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt low, Nat.add_zero] at digit
  exact Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr digit) prod

/-- Pocklington is applied only to the list product. The factor 2p follows
from the order of 2. Pocklington supplies the entire power of each listed
prime, so the implication even allows repetitions in the list. -/
public theorem parity_criterion {p : ℕ} {L : List ℕ}
    (hp : p.Prime) (hp3 : 3 < p)
    (primes : ∀ q ∈ L, Nat.Prime q ∧ q ≠ 2 ∧ q ≠ p)
    (split : 2 * p * L.prod ∣ number p - 1)
    (bound : number p < (2 * p * L.prod) ^ 3)
    (fermat : 3 ^ (number p - 1) ≡ 1 [MOD number p])
    (gcds : ∀ q ∈ L, Nat.gcd (3 ^ ((number p - 1) / q) - 1) (number p) = 1)
    (digit : number p / (2 * p * L.prod) ^ 2 % 2 = 1) : Nat.Prime (number p) := by
  have odd := hp.odd_of_ne_two (by omega)
  have h8 := number_mod_eight odd hp3.le
  have heq : 3 * number p = 2 ^ p + 1 := by
    exact Nat.mul_div_cancel' (by simpa using odd.nat_add_dvd_pow_add_pow 2 1)
  have cop : Nat.Coprime (2*p) L.prod := by
    refine Nat.coprime_list_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨h, h₂, hₚ⟩ := primes q hq
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes Nat.prime_two h).mpr h₂.symm,
       (Nat.coprime_primes hp h).mpr hₚ.symm⟩
  have hd : L.prod ∣ number p - 1 := dvd_trans (dvd_mul_left _ _) split
  have tests : ∀ q ∈ L.prod.primeFactors,
      Nat.gcd (3 ^ ((number p - 1) / q) - 1) (number p) = 1 := by
    intro q hq
    obtain ⟨h, hdq, _⟩ := Nat.mem_primeFactors.mp hq
    exact gcds q (mem_list_primes_of_dvd_prod h.prime (fun x hx => (primes x hx).1.prime) hdq)
  refine prime_of_odd_digit (by omega) ((even_two.mul_right p).mul_right L.prod)
    bound digit fun l hl hln => ?_
  have hq := pocklington_test (number p) L.prod (by omega) hd
    (fun q h => ⟨3, fermat, tests q h⟩) l hl hln
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hl.one_le] at hq ⊢
  exact cop.mul_dvd_of_dvd_of_dvd (two_mul_dvd_sub_one hp (by omega) heq fermat hl hln) hq

end Wagstaff
