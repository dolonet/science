import LowPart

namespace Andreev.VNP

open MvPolynomial
open scoped BigOperators

variable {U R : Type} [Field R]

theorem low_same {d : ℕ} {p : MvPolynomial U R} (h : p.totalDegree ≤ d) : low d p = p := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_low]
  by_cases ha : mass a ≤ d
  · rw [if_pos ha]
  · have hz : coeff a p = 0 := by
      by_contra hn
      exact ha ((le_totalDegree (mem_support_iff.mpr hn)).trans h)
    rw [if_neg ha, hz]

@[simp] theorem low_one (d : ℕ) : low d (1 : MvPolynomial U R) = 1 :=
  low_same (by simp)

theorem low_sum {A : Type} (d : ℕ) (s : Finset A) (f : A → MvPolynomial U R) :
    low d (∑ a ∈ s, f a) = ∑ a ∈ s, low d (f a) := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_low, coeff_sum]
  by_cases ha : mass a ≤ d <;> simp [ha]

theorem low_C_mul (d : ℕ) (c : R) (p : MvPolynomial U R) :
    low d (C c * p) = C c * low d p := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_low, coeff_C_mul]
  by_cases ha : mass a ≤ d <;> simp [ha]

theorem low_add (d : ℕ) (p q : MvPolynomial U R) : low d (p + q) = low d p + low d q := by
  apply MvPolynomial.ext
  intro a
  simp only [coeff_low, coeff_add]
  by_cases ha : mass a ≤ d <;> simp [ha]

@[simp] theorem low_C (d : ℕ) (c : R) : low d (C c : MvPolynomial U R) = C c :=
  low_same (by simp)

#print axioms Andreev.VNP.low_same
#print axioms Andreev.VNP.low_one
#print axioms Andreev.VNP.low_sum
#print axioms Andreev.VNP.low_C_mul
#print axioms Andreev.VNP.low_add
#print axioms Andreev.VNP.low_C

end Andreev.VNP
