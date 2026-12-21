import LiftWeight
import LiftMargin

namespace Andreev.Nonprime

open Andreev.Network Andreev.Bit

theorem constants (u : UniversalFamily) :
    ∃ B C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {p h k : ℕ}, 2 ≤ p → 2 ≤ h →
      (∀ s : ℕ, 2 ≤ s →
        Margin C c (p^h) h k (((s : ℝ)+2) * Real.logb 2 ((p^h : ℕ) : ℝ)) →
        Budget p h s k (B * (((s : ℝ)+2) * Real.logb 2 ((p^h : ℕ) : ℝ)))) ∧
      (∀ s : CircuitSize,
        Margin C c (p^h) h k (programScale s * Real.logb 2 ((p^h : ℕ) : ℝ)) →
        Budget p h (u.gates s) k (B * (programScale s * Real.logb 2 ((p^h : ℕ) : ℝ)))) := by
  obtain ⟨B,hb,scale⟩ := weights u
  have one : (1 : ℝ) ≤ B := by exact_mod_cast hb
  refine ⟨B, 2^70 * (B : ℝ)^3, 1/(2*(B : ℝ)), by positivity, by positivity, ?_⟩
  intro p h k hp hh
  have hq : 2 ≤ p^h := hp.trans (Nat.le_self_pow (by omega) _)
  exact ⟨fun s hs m => Margin.budget one hp hh hs ((scale hq).1 s) m,
    fun s m => Margin.budget one hp hh (s.property.trans (u.lower s)) ((scale hq).2 s) m⟩

#print axioms constants

end Andreev.Nonprime
