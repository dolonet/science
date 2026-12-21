import NearData

namespace Andreev.NearTable.Layout

variable {K : Type} [Field K] [Fintype K] {n : ℕ} (l : Layout K n)

noncomputable def fill (x : Fin n → Bool) (a : K) (z : K) : K := by
  classical
  exact (if l.extra = z then a else 0) +
    ∑ i, if l.addr i = z then l.symbol i (x i) else 0

theorem fill_extra (x : Fin n → Bool) (a : K) : l.fill x a l.extra = a := by
  classical
  simp [fill, l.apart]

theorem fill_bit (x : Fin n → Bool) (a : K) (i : Fin n) :
    l.fill x a (l.addr i) = l.symbol i (x i) := by
  classical
  simp only [fill, if_neg (l.apart i).symm, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact if_neg (fun he => h (l.addr.injective he))
  · simp

theorem fill_outside (x : Fin n → Bool) (a z : K) (h : z ≠ l.extra)
    (ht : ∀ i, l.addr i ≠ z) : l.fill x a z = 0 := by
  classical
  simp [fill, h.symm, ht]

theorem fill_sum (x : Fin n → Bool) (a : K) : (∑ z, l.fill x a z) = a + l.code x := by
  classical
  simp only [fill, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K))]
  simp [Finset.sum_ite_eq, code]

theorem sum_zero [CharP K 2] (x : Fin n → Bool) (a : K) :
    (∑ z, l.fill x a z) = 0 ↔ a = l.code x := by
  rw [l.fill_sum, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

#print axioms Andreev.NearTable.Layout.fill_extra
#print axioms Andreev.NearTable.Layout.fill_bit
#print axioms Andreev.NearTable.Layout.fill_outside
#print axioms Andreev.NearTable.Layout.fill_sum
#print axioms Andreev.NearTable.Layout.sum_zero

end Andreev.NearTable.Layout
