import CostPrefix
import CostSwitch
import CostJohnson
import CostAmplify

namespace Andreev.Cost

open DG285.ProgramCost DG285.Plane Andreev.Network

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset K} {s H : ℕ}

private theorem log_pos (hH : 1 ≤ H) : 0 < Real.logb 2 ((2:ℝ) * H) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < 2 * H by omega))

/-- One OR instance forces a large field even if the table has extra
switches and the representation only promises existence on positive inputs. -/
theorem individual_lower (hs : 64 ≤ s) (hH : 1 ≤ H)
    (T : Table S ((s+1)/2)) (u : Program S)
    (small : ∀ i b, (T.dataList i b).card ≤ H)
    (ok : ∀ x, x ≠ (fun _ => false) → Accepts T (johnson (Fintype.card K)) u x) :
    (s : ℝ)^2 * Real.logb 2 s <
      32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  let q := Fintype.card K
  have hn : (s+1)/2 ≤ q := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  have hq : 32 ≤ q := by omega
  have hw := or_width T u hH small ok
  have s4 : (s:ℝ)/4 ≤ (((s+1)/2 : ℕ):ℝ) - 1 := by
    have e : (s:ℝ) + 4 ≤ 4 * (((s+1)/2 : ℕ):ℝ) := by
      exact_mod_cast (show s + 4 ≤ 4 * ((s+1)/2) by omega)
    linarith
  have sl : 0 ≤ Real.logb 2 (s:ℝ) :=
    (Real.logb_pos (by norm_num : (1:ℝ)<2) (by exact_mod_cast (show 1 < s by omega))).le
  have ha := amplify (johnson_pos hq) ((johnson_test (by omega : 2 ≤ q)).mp le_rfl)
    (log_pos hH) (div_nonneg sl (by norm_num)) (half_log (by omega : 4 ≤ s) (by omega : s ≤ 2*q))
    (by positivity : 0 ≤ (s:ℝ)/4) (s4.trans hw)
  change (s:ℝ)^2 * Real.logb 2 s < 32 * q * (Real.logb 2 ((2:ℝ) * H))^2
  linarith only [ha]

theorem universal_data_lower (hs : 64 ≤ s) (hH : 1 ≤ H)
    (T : Table S s) (hu : Universal T (johnson (Fintype.card K)))
    (small : ∀ i b, (T.dataList i b).card ≤ H) :
    (s : ℝ)^2 * Real.logb 2 s <
      32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  obtain ⟨hn,u,ok⟩ := universal_or hu (by omega)
  exact individual_lower hs hH (prefixTable T hn) u (fun i => small (Fin.castLE hn i)) ok

theorem universal_switch_lower :
    ∃ N : ℕ, ∀ {s H : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T (johnson (Fintype.card K)) → 1 ≤ H →
      (∀ z b, ((T.switchAvailable z).filter (fun a => T.label z a = b)).card ≤ H) →
      (s : ℝ)^2 * (Real.logb 2 s)^3 <
        4 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  obtain ⟨N,hn⟩ := switch_cost (1/2) (by norm_num)
  refine ⟨max 32 N, ?_⟩
  intro s H K _ _ _ S T hs hu hH width
  obtain ⟨h32,hN⟩ := max_le_iff.mp hs
  have hq : s ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective T.dataAddress T.dataAddress.injective
  have pos : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
  have sl := Real.logb_pos (by norm_num : (1:ℝ) < 2) pos
  have logs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans pos) (Nat.cast_le.mpr hq)
  have hw := hn T hN hu hH width
  have ha := amplify (johnson_pos (h32.trans hq))
    ((johnson_test (by omega : 2 ≤ Fintype.card K)).mp le_rfl)
    (log_pos hH) sl.le logs (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) sl.le) hw
  linarith only [ha]

#print axioms individual_lower
#print axioms universal_data_lower
#print axioms universal_switch_lower

end Andreev.Cost
