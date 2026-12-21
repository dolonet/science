import PowerTest

namespace Andreev.Signs

open Polynomial

/-- An irreducible factor of odd multiplicity obstructs a square. -/
theorem odd_obstruction {K : Type} [Field K] (P Q R : K[X])
    (hp : Irreducible P) {m : ℕ} (hm : Odd m) (hq : ¬ P ∣ Q)
    (hr : ¬ P ∣ R) : ¬ ∃ G : K[X], P ^ m * Q * R = G ^ 2 := by
  obtain ⟨n, rfl⟩ := hm
  have hp' : Prime P := hp.prime
  induction n with
  | zero =>
    rintro ⟨G, hG⟩
    rw [mul_zero, zero_add, pow_one] at hG
    have hd : P ∣ G ^ 2 := hG ▸ dvd_mul_of_dvd_left (dvd_mul_right P Q) R
    obtain ⟨S, rfl⟩ := hp'.dvd_of_dvd_pow hd
    have he : P * (Q * R) = P * (P * S ^ 2) := by
      calc
        P * (Q * R) = P * Q * R := by rw [mul_assoc]
        _ = (P * S) ^ 2 := hG
        _ = P * (P * S ^ 2) := by ring
    have hqr : P ∣ Q * R := ⟨S ^ 2, mul_left_cancel₀ hp.ne_zero he⟩
    exact (hp'.dvd_mul.mp hqr).elim hq hr
  | succ n ih =>
    rintro ⟨G, hG⟩
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add] at hG
    have hd : P ∣ G ^ 2 := by
      rw [← hG]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self P (by decide : 2 ≠ 0)) _) _) _
    obtain ⟨S, rfl⟩ := hp'.dvd_of_dvd_pow hd
    have he : P ^ 2 * (P ^ (2 * n + 1) * Q * R) = P ^ 2 * S ^ 2 := by
      calc
        _ = P ^ (2 * n + 1) * P ^ 2 * Q * R := by ring
        _ = (P * S) ^ 2 := hG
        _ = _ := mul_pow P S 2
    exact ih ⟨S, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) he⟩

end Andreev.Signs

#print axioms Andreev.Signs.odd_obstruction
