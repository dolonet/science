import TourMinimum
import TourField
import TourLog
import TourPowerBound

namespace Andreev.Direct

open DG285.Plane Andreev.Projection DG29.NW

theorem direct_upper (n : ℕ) :
    ∃ (m : ℕ) (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 4^m ∧
      (4 : ℝ)^m ≤ 2^47*((n+2 : ℕ) : ℝ)^2*(Real.logb 2 (n+2 : ℕ))^5 ∧
      ∀ (B : Type) [Field B], SimpleProjection B (nisanWigderson K B (johnson (Fintype.card K)))
        (HC B n) := by
  obtain ⟨m,K,field,ft,card,bound,proj⟩ := tour_field n
  have limit := tour_log (by omega : 2 ≤ n+2) bound
  push_cast at limit
  exact ⟨m,K,field,ft,card,by push_cast; exact limit,proj⟩

theorem minimum_exists (B : Type) [Field B] : ∃! Q, CycleMinimum B Q := by
  apply cycle_minimum
  intro n
  obtain ⟨m,K,field,ft,card,_,proj⟩ := direct_upper n
  exact ⟨4^m,K,field,ft,card,simple_projection (proj B)⟩

theorem minimum_upper (B : Type) [Field B] {Q : ℕ → ℕ} (h : CycleMinimum B Q) (n : ℕ) :
    (Q n : ℝ) ≤ 2^47*((n+2 : ℕ) : ℝ)^2*(Real.logb 2 (n+2 : ℕ))^5 := by
  obtain ⟨m,K,field,ft,card,bound,proj⟩ := direct_upper n
  have up := (h n).2 (4^m) ⟨K,field,ft,card,simple_projection (proj B)⟩
  exact (show (Q n : ℝ) ≤ 4^m by exact_mod_cast up).trans bound

/-- Uniform in the coefficient field. Index n denotes a cycle on n+2 vertices. -/
theorem direct_cycles {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n+2 → ∀ (B : Type) [Field B] (Q : ℕ → ℕ),
      CycleMinimum B Q →
      (2-ε)*((n+2 : ℕ) : ℝ)^2*Real.logb 2 (n+2 : ℕ) ≤ (Q n : ℝ) ∧
      (Q n : ℝ) ≤ 2^47*((n+2 : ℕ) : ℝ)^2*(Real.logb 2 (n+2 : ℕ))^5 ∧
      ((n+2 : ℕ) : ℝ)^2 ≤ Q n ∧ (Q n : ℝ) ≤ ((n+2 : ℕ) : ℝ)^(2+ε : ℝ) := by
  obtain ⟨A,low⟩ := minimum_lower he
  obtain ⟨C,base⟩ := minimum_lower (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D,power⟩ := tour_power he
  refine ⟨max A (max C D),fun n hn B _ Q h => ?_⟩
  have high := minimum_upper B h n
  refine ⟨low n (by omega) B Q h,high,?_,high.trans (power _ (by omega))⟩
  have bound := base n (by omega) B Q h
  have log : (1 : ℝ) ≤ Real.logb 2 (n+2 : ℕ) := by
    have le : (2 : ℝ) ≤ (n+2 : ℕ) := by exact_mod_cast (show 2 ≤ n+2 by omega)
    exact (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) le)
  rw [show (2 : ℝ)-1 = 1 by norm_num, one_mul] at bound
  exact (le_mul_of_one_le_right (sq_nonneg _) log).trans bound

#print axioms direct_upper
#print axioms minimum_exists
#print axioms minimum_upper
#print axioms direct_cycles

end Andreev.Direct
