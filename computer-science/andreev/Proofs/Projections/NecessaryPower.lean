import ReciprocalGap
import AbsorbLog

namespace Andreev.Cuts

/-- Every field realizing all verifiers satisfies the necessary power bound. -/
theorem necessary_power {q k : ℕ → ℕ} {α : ℝ} (pos : 0 < α) (law : PowerGap q k α) (hk : ∀ i, k (q i) < q i) (ε : ℝ) (he : 0 < ε) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ∀ i (K : Type) [Field K] [Fintype K], Fintype.card K = q i → RealizesAll K (k (q i)) s → (s : ℝ)^(1/α-ε) ≤ (q i : ℝ) := by
  obtain ⟨β, δ, hβ, hδ, gap, exponent⟩ := (reciprocal_gap pos he).2
  obtain ⟨D, hD, necessary⟩ := verifier_necessary
  obtain ⟨B, absorb⟩ := absorb_log gap D
  obtain ⟨N, power⟩ := law δ hδ
  let T := max 1 (max B N)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨D * T, ?_⟩
  intro s hs i K _ _ card all
  have large : D ≤ s := (Nat.le_mul_of_pos_right _ (by omega)).trans hs
  obtain ⟨size, margin⟩ := necessary s large K (k (q i)) (card ▸ hk i) all
  rw [card] at size margin
  have hq : T ≤ q i := Nat.le_of_mul_le_mul_left (hs.trans size) hD
  have hB : B ≤ q i := (le_max_left B N).trans ((le_max_right 1 _).trans hq)
  have hN : N ≤ q i := (le_max_right B N).trans ((le_max_right 1 _).trans hq)
  have hpower : (s : ℝ) ≤ (q i : ℝ)^β :=
    margin.trans (absorb (q i) (k (q i)) hB (hk i) (power i hN).2)
  have one : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  calc
    (s : ℝ)^(1/α-ε) ≤ (s : ℝ)^(1/β) := Real.rpow_le_rpow_of_exponent_le one exponent
    _ ≤ ((q i : ℝ)^β)^(1/β) := Real.rpow_le_rpow (Nat.cast_nonneg _) hpower (by positivity)
    _ = (q i : ℝ) := by
      rw [one_div, Real.rpow_rpow_inv (Nat.cast_nonneg _) hβ.ne']

end Andreev.Cuts

#print axioms Andreev.Cuts.necessary_power
