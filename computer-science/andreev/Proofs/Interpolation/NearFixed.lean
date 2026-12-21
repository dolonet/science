import NearGrowth
import NearTarget
import FixedFactor
import WindowRoom

namespace Andreev.Bit

open Andreev.Network

/-- An integer threshold for every positive exponent, on powers of one prime. -/
theorem near_fixed {p : ℕ} (hp : p.Prime) {θ : ℝ} (pos : 0 < θ)
    (k : ℕ → ℕ) (B : ℕ)
    (gap : ∀ h : ℕ, B ≤ p^h →
      ((p^h : ℕ) : ℝ)^θ ≤ min ((k (p^h) : ℝ)+1) (((p^h : ℕ) : ℝ)-k (p^h))) :
    ∃ N C d : ℕ, 1 ≤ d ∧ ∀ s h : ℕ, nearTarget N C d s ≤ p^h →
      2 ≤ h ∧ (48504000000 : ℝ) * s * Real.logb 2 ((p^h : ℕ) : ℝ) ≤
        fixedMargin p h (k (p^h)) := by
  obtain ⟨r, hr, M, margin⟩ := window_room pos
  obtain ⟨d,hd,grow⟩ := near_growth hr
  let N := B + M + p
  let C := p * 48504000000
  refine ⟨N,C,d,hd,?_⟩
  intro s h large
  let x := 2+N+C*s
  have two : 2 ≤ x := (Nat.le_add_right 2 N).trans (Nat.le_add_right _ _)
  have lower : x ≤ p^h := (nearTarget_le hd).trans large
  have lb : B ≤ p^h ∧ M ≤ p^h ∧ p < p^h := by
    have bound : 2 + N ≤ p^h := (Nat.le_add_right _ _).trans lower
    have low : N < p^h := lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide)) bound
    have hsum : B+M ≤ p^h := (Nat.le_add_right _ p).trans low.le
    exact ⟨(Nat.le_add_right _ M).trans hsum, (Nat.le_add_left _ B).trans hsum,
      lt_of_le_of_lt (Nat.le_add_left p (B+M)) low⟩
  have hh : 2 ≤ h := by
    by_contra hn
    have strict := lb.2.2
    have prime := hp.two_le
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> simp only [pow_zero,pow_one] at strict <;> omega
  refine ⟨hh,point_to_fixed hp.two_le hh (by positivity) ?_⟩
  have need : p * (48504000000 * s) ≤ x := by
    dsimp [x,C]
    rw [← Nat.mul_assoc]
    exact Nat.le_add_left _ _
  have factor : (p : ℝ) * (48504000000 * s) ≤ x := by exact_mod_cast need
  exact factor.trans ((grow x _ two large).trans (margin _ _ lb.2.1 (gap _ lb.1)))

#print axioms near_fixed

end Andreev.Bit
