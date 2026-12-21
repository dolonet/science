import SignProduct
import SignSum

namespace Andreev.Signs

open Finset Polynomial Andreev.PowerTest

/-- Count the positive and zero terms separately in the correlation estimate. -/
theorem sign_bound {K : Type} [Field K] [Fintype K] (hc : ringChar K ≠ 2)
    (H : K[X]) {d : ℕ} (hd : 0 < d) (deg : H.natDegree ≤ 2*d)
    (small : 100 * ((2*d : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (bad : ¬∃ G : K[X], H = G^2) :
    (∑ x : K, signValue (H.eval x)) ≤ 10 * d * Real.sqrt (Fintype.card K) := by
  classical
  have hn : H ≠ 0 := fun h => bad ⟨0, by simp [h]⟩
  let P := Finset.univ.filter fun x => H.eval x ≠ 0 ∧ IsSquare (H.eval x)
  let Z := Finset.univ.filter fun x => H.eval x = 0
  have zeros : Z.card ≤ H.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    exact (mem_roots hn).mpr (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
  have even : 2 ∣ Fintype.card K - 1 := by
    have e := FiniteField.odd_card_of_char_ne_two hc
    omega
  have good := power_test H P (le_refl 2) even hd rfl small deg (by
    intro x hx
    obtain ⟨ne, v, hv⟩ := (mem_filter.mp hx).2
    exact ⟨v, fun h => ne (by simp [hv, h]), by rw [pow_two, hv]⟩) bad
  have total := sign_sum (fun x => signValue (H.eval x)) P Z (fun _ => sign_le _) (by
    intro x hx
    simp [signValue, (mem_filter.mp hx).2]) (by
    intro x hP hZ
    have ne : H.eval x ≠ 0 := fun e => hZ (mem_filter.mpr ⟨mem_univ _, e⟩)
    have ns : ¬IsSquare (H.eval x) := fun hs => hP (mem_filter.mpr ⟨mem_univ _, ne, hs⟩)
    simp [signValue, ne, ns])
  have z : (Z.card : ℝ) ≤ 2*d := by exact_mod_cast zeros.trans deg
  have one : 1 ≤ Real.sqrt (Fintype.card K) := by
    have h : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
    simpa using Real.sqrt_le_sqrt h
  have h := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) one
  push_cast at good
  linarith only [total, good, z, h]

#print axioms sign_bound

end Andreev.Signs
