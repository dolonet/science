import WitnessCost

namespace Andreev.VNP

open MvPolynomial
open scoped Classical

variable {U R : Type} [Field R]

def mass (a : U →₀ ℕ) := a.sum (fun _ n => n)

noncomputable def low (d : ℕ) (p : MvPolynomial U R) : MvPolynomial U R :=
  ∑ a ∈ p.support, if mass a ≤ d then monomial a (coeff a p) else 0

theorem coeff_low (d : ℕ) (p : MvPolynomial U R) (a : U →₀ ℕ) :
    coeff a (low d p) = if mass a ≤ d then coeff a p else 0 := by
  classical
  rw [low, coeff_sum]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · split <;> simp
    · intro b _ hb
      split <;> simp [coeff_monomial, hb, Ne.symm hb]
  · have h : coeff a p = 0 := not_not.mp (by simpa only [mem_support_iff] using ha)
    simp only [h, ite_self]
    exact Finset.sum_eq_zero fun b hb => by
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      split <;> simp [coeff_monomial, ne, Ne.symm ne]

#print axioms coeff_low

end Andreev.VNP
