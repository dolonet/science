module

public import PrimeCert.Pocklington3
import PrimeCert.ForMathlib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Wagstaff

/-- The version of the BLS criterion for the separate discriminant check. Expressing the
exclusion without subtraction covers negative integer discriminants too. -/
public theorem bls {N F R : ℕ} (hN : 2 ≤ N) (hF : 1 < F)
    (he : Even F) (ho : Odd R) (split : N = F * R + 1) (bound : N < F ^ 3)
    (witnesses : ∀ q ∈ F.primeFactors, ∃ a : ℕ, a ^ (N - 1) ≡ 1 [MOD N] ∧
        Nat.gcd (a ^ ((N - 1) / q) - 1) N = 1)
    (disc : ∀ z : ℕ, (R % (2 * F))^2 ≠ z^2 + 8 * (R / (2 * F))) : N.Prime := by
  have hd : F ∣ N - 1 := by rw [split, Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have all := Nat.modEq_one_of_dvd_of_prime N F (pocklington_test N F (by omega) hd witnesses)
  refine (Nat.prime_iff_not_exists_mul_eq' N).mpr ⟨hN, ?_⟩
  rintro ⟨a, b, ha, _, hb, _, hab⟩
  obtain ⟨x, rfl⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ a)).mp
    (all a (hab ▸ dvd_mul_right _ _)).symm
  obtain ⟨y, rfl⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ b)).mp
    (all b (hab ▸ dvd_mul_left _ _)).symm
  have hx : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hy : 1 ≤ y := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have hR : R = F * (x*y) + (x+y) := by
    apply Nat.mul_left_cancel (by omega : 0 < F)
    rw [split] at hab
    nlinarith only [hab]
  have hxy : x * y < F := by
    apply Nat.lt_of_mul_lt_mul_left (a := F*F)
    rw [split, hR] at bound
    nlinarith only [bound, Nat.zero_le (F*(x+y))]
  have hsum : x + y < 2 * F := by
    have : x + y ≤ x * y + 1 := by nlinarith
    omega
  have hexy : Even (x*y) := by
    rw [hR] at ho
    have hodd : Odd (x+y) := (Nat.odd_add'.mp ho).mpr (he.mul_right _)
    rw [Nat.even_mul]
    rw [Nat.odd_add, ← Nat.not_even_iff_odd] at hodd
    exact (em (Even x)).imp id hodd.mp
  obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp hexy
  rw [hu, show F*(2*u) = 2*F*u by ring] at hR
  apply disc (max x y - min x y)
  rw [hR, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hsum, Nat.add_zero, Nat.add_sq_eq_dist_sq_add_four_mul, hu]
  ring

end Wagstaff
