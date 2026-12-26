import Grid.Corrections
import Grid.IsolationClasses

/-! # Section 6. Fixed cross-section limits for the actual truth tables -/

namespace Grid.Estimates
open Finset

theorem log2_pow_two (k : ℕ) : (2^k:ℕ).log2 = k := by
  have hp : (2^k:ℕ) ≠ 0 := by positivity
  apply le_antisymm _ ((Nat.le_log2 hp).mpr le_rfl)
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt hp,pow_succ]
  have := Nat.one_le_pow k 2 (by decide)
  omega

theorem figure_information {d : ℕ} (a : Fin d → ℤ) :
    (((Classes.dictionaries (axes (Fin d)) (screen a)).card.log2:ℕ):ℚ)/2^volume a =
      (counts a).v := by
  rw [Classes.card_dictionaries,log2_pow_two]
  rfl

theorem white_mass {d : ℕ} (a : Fin d → ℤ) (i : Fin d) :
    noBlack (a i).toNat (area a i) (counts a) =
      (figures (axes _) (screen a)).card / (3:ℚ)^volume a := by
  rw [noBlack,area_volume,beta,div_pow,counts]
  field_simp

variable {d : ℕ → ℕ} (a : ∀ k, Fin (d k) → ℤ) (l : ∀ k, Fin (d k)) {t : ℕ}
    (hn : ∀ k ≥ 2, ∀ i, 1 ≤ a k i)
    (hN : ∀ k ≥ 2, (a k (l k)).toNat = k)
    (ht : ∀ k ≥ 2, area (a k) (l k) = t)

theorem strip_actual :
    Converges (fun k => ((counts (a k)).r-(counts (a k)).a)/(counts (a k)).r) (2*mu t) ∧
    Converges (fun k => noBlack k t (counts (a k))/(counts (a k)).r) 0 ∧
    Converges (fun k => ((counts (a k)).a-(counts (a k)).g-noBlack k t (counts (a k)))/
      (counts (a k)).r) (1-2*mu t-gamma t) ∧
    Converges (fun k => (counts (a k)).g/(counts (a k)).r) (gamma t) ∧
    Converges (fun k => (counts (a k)).g/(counts (a k)).a) (ratioFull t) := by
  apply strips_limit (c:=fun k => counts (a k))
  intro k hk
  have he := strip_counts (n:=a k) (hn k hk) (l k) (by rw [hN k hk]; exact hk)
  rwa [hN k hk,ht k hk] at he

theorem information_limit :
    Converges (fun k =>
      ((Classes.dictionaries (axes _) (screen (a k))).card.log2:ℚ) / 2^volume (a k)) (1-lam t) := by
  simp_rw [figure_information]
  apply geometric_limit_full (n₀:=2) (by norm_num : (0:ℚ) < 1)
    (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
  intro k hk
  obtain ⟨_,_,u⟩ := theorem12 (n:=a k) (hn k hk) (l k) (by rw [hN k hk]; exact hk)
  rw [hN k hk, ht k hk] at u
  rw [one_mul,abs_le]
  exact ⟨u.figures.1,u.figures.2.trans (by positivity)⟩

end Grid.Estimates
