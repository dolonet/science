import SignBound
import OddFactor
import OddObstruction
import ShiftException

namespace Andreev.Signs

open Finset Polynomial

/-- Only the shifts sharing a selected odd factor can escape the power test. -/
theorem sign_correlation {K : Type} [Field K] [Fintype K] (hc : ringChar K ≠ 2)
    (H : K[X]) (hne : H ≠ 0) {d : ℕ} (hd : 0 < d) (deg : H.natDegree ≤ d)
    (small : 100 * ((2*d : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (bad : ¬∃ (c : K) (G : K[X]), c ≠ 0 ∧ H = C c * G^2) :
    ∃ E : Finset K, E.card ≤ d ∧ ∀ a : K, a ∉ E →
      (∑ x : K, signValue (H.eval x) * signValue (H.eval (x+a))) ≤
        10 * d * Real.sqrt (Fintype.card K) := by
  obtain ⟨P, hp, m, Q, hm, eq, hq⟩ := odd_factor H hne bad
  obtain ⟨E, size, exc⟩ := shift_exception H P hne hp
  refine ⟨E, size.trans deg, fun a ha => ?_⟩
  let R := H.comp (X + C a)
  have no : ¬∃ G : K[X], H * R = G^2 := by
    rw [eq]
    exact odd_obstruction P Q R hp hm hq (exc a ha)
  have dr : R.natDegree ≤ d := by
    rw [show R = H.comp (X + C a) from rfl, natDegree_comp, natDegree_X_add_C, mul_one]
    exact deg
  have bound : (H * R).natDegree ≤ 2*d :=
    natDegree_mul_le.trans (show H.natDegree + R.natDegree ≤ 2*d by omega)
  simpa only [R, eval_mul, eval_comp, eval_add, eval_X, eval_C, sign_mul hc] using
    sign_bound hc (H * R) hd bound small no

#print axioms sign_correlation

end Andreev.Signs
