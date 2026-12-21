import LowPart

namespace Andreev.VNP

open MvPolynomial

variable {U R : Type} [Field R]

private theorem mass_add (a b : U →₀ ℕ) : mass (a + b) = mass a + mass b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem eq_zero_of_mass_zero {a : U →₀ ℕ} (h : mass a = 0) : a = 0 := by
  classical
  have vanish := (Finset.sum_eq_zero_iff_of_nonneg
    (s := a.support) (f := a) (fun i _ => Nat.zero_le (a i))).mp h
  apply Finsupp.ext
  intro i
  by_contra hi
  have hn : a i ≠ 0 := by simpa using hi
  exact hn (vanish i (Finsupp.mem_support_iff.mpr hn))

private theorem coeff_pow_mul_of_mass_lt (p q : MvPolynomial U R)
    (hz : constantCoeff p = 0) (m : ℕ) (a : U →₀ ℕ) (ha : mass a < m) :
    coeff a (p ^ m * q) = 0 := by
  classical
  induction m generalizing a with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ m ih =>
      rw [pow_succ', mul_assoc, coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨b, c⟩ hbc
      have hsum : mass b + mass c = mass a := by
        rw [← mass_add, Finset.mem_antidiagonal.mp hbc]
      by_cases hb : mass b = 0
      · have hb0 := eq_zero_of_mass_zero hb
        change coeff b p * coeff c (p ^ m * q) = 0
        rw [hb0, ← constantCoeff_eq, hz, zero_mul]
      · have hc : mass c < m := by omega
        exact mul_eq_zero_of_right _ (ih c hc)

theorem low_overflow {d m : ℕ} (p q : MvPolynomial U R)
    (hz : constantCoeff p = 0) (hm : d < m) : low d (p ^ m * q) = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_low, coeff_zero]
  split
  · exact coeff_pow_mul_of_mass_lt p q hz m a (lt_of_le_of_lt ‹mass a ≤ d› hm)
  · rfl

#print axioms Andreev.VNP.low_overflow

end Andreev.VNP
