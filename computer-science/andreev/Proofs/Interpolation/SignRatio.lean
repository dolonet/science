import SignRows

namespace Andreev.Signs

open Polynomial

/-- A detecting set represents the square class of each nonzero value. -/
theorem sign_ratio {K : Type} [Field K] {R : Finset K} {d : ℕ}
    (test : Detects R d) (size : d < R.card) (H : K[X])
    (deg : H.natDegree ≤ d) (x : K) :
    ∃ y ∈ R, ∃ r : K, H.eval x = r^2 * H.eval y := by
  classical
  by_cases hx : H.eval x = 0
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt size)
    exact ⟨y, hy, 0, by simp [hx]⟩
  let A := C (H.eval x) * H
  have evalA (z : K) : A.eval z = H.eval x * H.eval z := by simp [A]
  have adeg : A.natDegree ≤ d := (natDegree_C_mul_le _ _).trans deg
  have ane : A ≠ 0 := by
    intro h
    exact (mul_ne_zero hx hx) (by simpa [h] using (evalA x).symm)
  by_cases h : ∃ (c : K) (G : K[X]), c ≠ 0 ∧ A = C c * G^2
  · obtain ⟨c, G, _, factor⟩ := h
    have factors (z : K) : H.eval x * H.eval z = c * (G.eval z)^2 := by
      rw [← evalA, factor, eval_mul, eval_C, eval_pow]
    have exists_row : ∃ y ∈ R, A.eval y ≠ 0 := by
      by_contra! hzero
      exact ane (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' A R hzero (adeg.trans_lt size))
    obtain ⟨y, hy, hyne⟩ := exists_row
    have gy : G.eval y ≠ 0 := by
      intro hz
      exact hyne (by simp [factor, hz])
    refine ⟨y, hy, G.eval x / G.eval y, ?_⟩
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ gy)]
    apply mul_left_cancel₀ hx
    calc
      H.eval x * (H.eval x * (G.eval y)^2) =
          (H.eval x * H.eval x) * (G.eval y)^2 := by ring
      _ = c * (G.eval x)^2 * (G.eval y)^2 := by rw [factors x]
      _ = (G.eval x)^2 * (c * (G.eval y)^2) := by ring
      _ = H.eval x * ((G.eval x)^2 * H.eval y) := by rw [← factors y]; ring
  · obtain ⟨y, hy, hyne, v, hv⟩ := (test A ane adeg h).1
    rw [evalA] at hyne hv
    have hny : H.eval y ≠ 0 := right_ne_zero_of_mul hyne
    refine ⟨y, hy, v / H.eval y, ?_⟩
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hny)]
    calc
      H.eval x * (H.eval y)^2 = (H.eval x * H.eval y) * H.eval y := by ring
      _ = v^2 * H.eval y := by rw [hv, pow_two]

end Andreev.Signs

#print axioms Andreev.Signs.sign_ratio
