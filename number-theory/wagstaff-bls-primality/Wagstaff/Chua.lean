module
public import Wagstaff.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Wagstaff

/-- The residue of a Wagstaff number depends only on the exponent being odd and at least 3. -/
theorem number_mod_eight {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) : number p % 8 = 3 := by
  have h₃ : 3 ∣ 2 ^ p + 1 := by simpa using hodd.nat_add_dvd_pow_add_pow 2 1
  have h₈ : 8 ∣ 2 ^ p := pow_dvd_pow 2 hp
  unfold number
  omega

/-- At primes congruent to 3 modulo 8, Frobenius negates any square root of 2. -/
theorem sqrt_two_frobenius {Q : ℕ} [Fact Q.Prime] (hQ : Q % 8 = 3)
    {A : Type*} [CommRing A] [Algebra (ZMod Q) A] (t : A) (ht : t ^ 2 = 2) :
    t ^ Q = -t := by
  have hχ : legendreSym Q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hQ]
    decide
  have hz : (2 : ZMod Q) ^ (Q / 2) = -1 := by
    simpa only [hχ, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow Q 2).symm
  have ha : (2 : A) ^ (Q / 2) = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (algebraMap (ZMod Q) A) hz
  calc
    t ^ Q = t ^ (2 * (Q / 2) + 1) := by
      congr 1
      omega
    _ = -t := by rw [pow_succ, pow_mul, ht, ha, neg_one_mul]

/-- Chua's necessary congruence at base 3, in any commutative algebra over the prime field. -/
theorem chua_three {Q : ℕ} [Fact Q.Prime] (hQ : Q % 8 = 3)
    {A : Type*} [CommRing A] [Algebra (ZMod Q) A] (t : A) (ht : t ^ 2 = 2) :
    (3 + 2 * t) ^ ((Q + 1) / 2) = -1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  have : CharP A Q := (Algebra.charP_iff (ZMod Q) A Q).mp inferInstance
  calc
    (3 + 2 * t) ^ ((Q + 1) / 2) = ((1 + t) ^ 2) ^ ((Q + 1) / 2) := by
      rw [add_sq, ht]
      ring
    _ = (1 + t) ^ (Q + 1) := by rw [← pow_mul, show 2 * ((Q + 1) / 2) = Q + 1 by omega]
    _ = (1 + t) * (1 - t) := by
      rw [pow_succ', add_pow_char, one_pow, sqrt_two_frobenius hQ t ht, sub_eq_add_neg]
    _ = -1 := by
      rw [← sq_sub_sq, ht]
      ring

/-- Primality implies the auxiliary congruence for every odd exponent at least 3. -/
theorem number_chua_three {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hN : (number p).Prime)
    {A : Type*} [CommRing A] [Algebra (ZMod (number p)) A] (t : A) (ht : t ^ 2 = 2) :
    (3 + 2 * t) ^ ((number p + 1) / 2) = -1 := by
  have : Fact (number p).Prime := ⟨hN⟩
  exact chua_three (number_mod_eight hodd hp) t ht

end Wagstaff
