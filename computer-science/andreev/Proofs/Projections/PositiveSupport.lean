import Andreev.Projection
import NearGrowth

open scoped BigOperators

namespace Andreev.Cuts

/-- A monomial in a nonnegative sum occurs exactly when a positive summand contributes it. -/
theorem positive_support {ι X : Type} [Fintype ι] [DecidableEq X]
    (m : ι → X →₀ ℕ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (a : X →₀ ℕ) :
    a ∈ (∑ i, MvPolynomial.monomial (m i) (c i)).support ↔
      ∃ i, 0 < c i ∧ m i = a := by
  classical
  have hn : ∀ i, 0 ≤ (if m i = a then c i else 0) := by
    intro i
    split
    · exact hc i
    · exact le_rfl
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hsum : 0 ≤ ∑ i, if m i = a then c i else 0 :=
    Finset.sum_nonneg fun i _ => hn i
  have hpos : (∑ i, if m i = a then c i else 0) ≠ 0 ↔
      0 < ∑ i, if m i = a then c i else 0 :=
    ⟨fun h => lt_of_le_of_ne hsum (Ne.symm h), fun h => ne_of_gt h⟩
  have hn' : (0 : ι → ℝ) ≤ fun i => if m i = a then c i else 0 := hn
  rw [hpos, Fintype.sum_pos_iff_of_nonneg hn', Pi.lt_def, and_iff_right hn']
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : m i = a
    · exact ⟨i, by simpa [h] using hi, h⟩
    · simp [h] at hi
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by simpa [h] using hi⟩

/-- Injective exponents preserve the support of a sum of unit monomials over any field. -/
theorem unit_support_of_injective {ι X F : Type} [Fintype ι] [DecidableEq X] [Field F]
    (m : ι → X →₀ ℕ) (hm : Function.Injective m) (a : X →₀ ℕ) :
    a ∈ (∑ i, MvPolynomial.monomial (m i) (1 : F)).support ↔ ∃ i, m i = a := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases ha : ∃ i, m i = a
  · obtain ⟨i, hi⟩ := ha
    have hsum : (∑ j, if m j = a then (1 : F) else 0) = 1 := by
      calc
        _ = (if m i = a then 1 else 0) :=
          Finset.sum_eq_single (f := fun j => if m j = a then (1 : F) else 0) i
            (fun j _ hj => if_neg fun h => hj (hm (h.trans hi.symm)))
            (fun h => False.elim (h (Finset.mem_univ i)))
        _ = 1 := if_pos hi
    simpa [hsum] using (show ∃ j, m j = a from ⟨i, hi⟩)
  · have hn : ∀ i, m i ≠ a := fun i h => ha ⟨i, h⟩
    simp [hn, ha]

#print axioms Andreev.Cuts.positive_support
#print axioms Andreev.Cuts.unit_support_of_injective

end Andreev.Cuts
