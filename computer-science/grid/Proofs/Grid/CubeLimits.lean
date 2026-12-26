import Grid.CubeRatios
import Grid.EstimatesMobility

/-! The three sampling limits on the cube, including the dominant term
from the two one-cell templates for the partial-search probability. -/
namespace Grid.Cube
open Estimates Finset

theorem main_pos (d : ℕ) : 0 < main d :=
  mul_pos (by norm_num) (pow_pos betaPos _)

theorem normalized {f : ℕ → ℚ} {q : ℚ}
    (h : ∀ d, |f d - q * main d| ≤ 20 * width d * mu (width d)) :
    Converges (fun d => f d / main d) q := by
  apply cube_error
  intro d
  have hp := main_pos d
  rw [div_sub' _ _ _ hp.ne',abs_div,abs_of_pos hp,div_le_iff hp,mul_comm (main d) q]
  refine (h d).trans ?_
  rw [scale]
  change 20 * (width d:ℚ) * _ ≤ 20 * (width d:ℚ) * (3/4:ℚ)^(width d) * main d
  have hm : rho (2*width d) ≤ main d :=
    by unfold main; linarith only [pow_nonneg betaPos.le (2*width d),show 0 ≤ rho (2*width d) from
      pow_nonneg betaPos.le _]
  rw [mul_comm (rho _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem leading : Equivalent diff main :=
  normalized (q:=1) (fun d => by rw [one_mul]; exact (common_bound d).1)

theorem denominator : Equivalent many main :=
  normalized (q:=1) (fun d => by rw [one_mul]; exact (common_bound d).2.1)

theorem negligible : Converges (fun d => num d / main d) 0 :=
  normalized (q:=0) (fun d => by rw [zero_mul]; exact (common_bound d).2.2)

theorem multiple_zero : Converges (fun d => num d / many d) 0 := by
  intro ε he
  obtain ⟨m,hm⟩ := denominator (1/2) (by norm_num)
  obtain ⟨k,hk⟩ := negligible (ε/2) (by linarith)
  refine ⟨max m k, fun d hd => ?_⟩
  have hp := (abs_lt.mp (hm d (by omega))).1
  have hi : 1/2 < many d / main d := by linarith only [hp]
  have hu := hk d (by omega)
  rw [sub_zero] at hu ⊢
  dsimp only at hu ⊢
  rw [← div_div_div_cancel_right _ (main_pos d).ne',abs_div,
    abs_of_pos (by linarith : 0 < many d / main d),div_lt_iff (by linarith)]
  exact hu.trans_le (by nlinarith only [he,hi])

theorem grows : ∀ M : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀, M ≤ area (side d) 0 := by
  exact fun M => ⟨M,fun d hd => by rw [area_eq]; exact hd.trans (Nat.le_of_succ_le (width_le d))⟩

theorem search_limit : Converges (fun d => (c d).r) 1 :=
  (growing_counts side (fun _ => 0) positive (fun _ _ => le_rfl) grows).2.2.2.1

theorem partial_fraction : Equivalent (fun d => diff d / (c d).r) main := by
  have ht := quotient_limit leading search_limit
  unfold Equivalent
  have e : (fun d => diff d / (c d).r / main d) =
      fun d => diff d / main d / (c d).r := by
    funext d; ring
  rw [e]
  exact ht

theorem samples :
    Converges (fun d => ((good (screen (side d))).card:ℚ) / (searches (screen (side d))).card) 1 ∧
    Converges (fun d => ((sample (screen (side d)) ∩ good (screen (side d))).card:ℚ)
      / (sample (screen (side d))).card) 0 ∧
    Converges (fun d => num d/many d) 0 :=
  ⟨representable_limit side (fun _ => 0) positive (fun _ _ => le_rfl) grows,
    conditional_limit side (fun _ => 0) positive (fun _ _ => le_rfl) grows,multiple_zero⟩

end Grid.Cube
