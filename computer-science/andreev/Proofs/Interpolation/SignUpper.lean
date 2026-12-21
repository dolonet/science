import SignEnergy
import SignShift
import SignProduct

open Polynomial Finset
open scoped BigOperators

namespace Andreev.Signs

/-- Exceptional shifts contribute at most one field order per pair. -/
theorem sign_upper {K : Type} [Field K] [Fintype K] (hc : ringChar K ≠ 2)
    (H : K[X]) {d : ℕ} (S E : Finset K) (size : E.card ≤ d)
    (good : ∀ a : K, a ∉ E →
      (∑ x : K, signValue (H.eval x) * signValue (H.eval (x + a))) ≤
        10 * d * Real.sqrt (Fintype.card K)) :
    (∑ x : K, (∑ y ∈ S, signValue (H.eval (x - y))) ^ 2) ≤
      (d : ℝ) * S.card * Fintype.card K +
        10 * d * Real.sqrt (Fintype.card K) * (S.card : ℝ) ^ 2 := by
  let C (a : K) := ∑ x : K, signValue (H.eval x) * signValue (H.eval (x + a))
  have all (a : K) : C a ≤ Fintype.card K := by
    calc
      C a ≤ ∑ _x : K, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        rw [← sign_mul hc]
        exact sign_le _
      _ = Fintype.card K := by simp
  rw [sign_energy (fun x => signValue (H.eval x)) S]
  refine (sign_shift C S E (by positivity) (by positivity) all good).trans ?_
  gcongr

end Andreev.Signs

#print axioms Andreev.Signs.sign_upper
