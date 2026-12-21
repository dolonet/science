import LowPart

namespace Andreev.VNP

open MvPolynomial

variable {U R : Type} [Field R]

private theorem mass_add (a b : U →₀ ℕ) : mass (a + b) = mass a + mass b := by
  classical
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem mass_single (v : U) (m : ℕ) : mass (Finsupp.single v m) = m := by
  exact Finsupp.sum_single_index rfl

theorem low_variable {d m : ℕ} (v : U) (p : MvPolynomial U R) (hm : m ≤ d) :
    low d (X v ^ m * p) = X v ^ m * low (d - m) p := by
  classical
  ext a
  rw [X_pow_eq_monomial, coeff_low, coeff_monomial_mul', coeff_monomial_mul']
  by_cases ha : Finsupp.single v m ≤ a
  · have hmass : mass a = mass (a - Finsupp.single v m) + m := by
      conv_lhs => rw [← tsub_add_cancel_of_le ha, mass_add, mass_single]
    have hcut : mass a ≤ d ↔ mass (a - Finsupp.single v m) ≤ d - m := by
      rw [hmass]
      omega
    simp [ha, hcut, coeff_low]
  · simp [ha]

#print axioms Andreev.VNP.low_variable

end Andreev.VNP
