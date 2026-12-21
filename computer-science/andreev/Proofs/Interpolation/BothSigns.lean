import SignCorrelation
import SignGap
import SignLower
import SignUpper

namespace Andreev.Signs

open Finset Polynomial

/-- Both signs occur on the differences of every sufficiently large set. -/
theorem both_signs {K : Type} [Field K] [Fintype K] (hc : ringChar K ≠ 2)
    (H : K[X]) (hne : H ≠ 0) {d : ℕ} (hd : 0 < d) (deg : H.natDegree ≤ d)
    (small : 100 * ((2*d : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (S : Finset K) (size : 16 * d * Real.sqrt (Fintype.card K) ≤ S.card)
    (bad : ¬∃ (c : K) (G : K[X]), c ≠ 0 ∧ H = C c * G^2) :
    (∃ x ∈ S, ∃ y ∈ S, H.eval (x-y) ≠ 0 ∧ IsSquare (H.eval (x-y))) ∧
    (∃ x ∈ S, ∃ y ∈ S, ¬IsSquare (H.eval (x-y))) := by
  classical
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hr : 1 ≤ Real.sqrt (Fintype.card K) := by simpa using Real.sqrt_le_sqrt hq
  have hs : d ≤ S.card := by
    have := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) hr
    exact_mod_cast (show (d : ℝ) ≤ S.card by linarith)
  obtain ⟨E, he, good⟩ := sign_correlation hc H hne hd deg small bad
  have upper := sign_upper hc H S E he good
  have gap := sign_gap hd' hq size
  have mixed (u : ℝ) (unit : u^2 = 1)
      (same : ∀ x ∈ S, ∀ y ∈ S, H.eval (x-y) ≠ 0 → signValue (H.eval (x-y)) = u) :
      False :=
    (not_le_of_gt gap) ((sign_lower H hne deg S hs unit same).trans upper)
  constructor
  · by_contra no
    apply mixed (-1) (by norm_num)
    intro x hx y hy ne
    have ns : ¬IsSquare (H.eval (x-y)) := fun sq => no ⟨x,hx,y,hy,ne,sq⟩
    simp [signValue, ne, ns]
  · by_contra no
    apply mixed 1 (by norm_num)
    intro x hx y hy ne
    have sq : IsSquare (H.eval (x-y)) := by
      by_contra ns
      exact no ⟨x,hx,y,hy,ns⟩
    simp [signValue, ne, sq]

#print axioms both_signs

end Andreev.Signs
