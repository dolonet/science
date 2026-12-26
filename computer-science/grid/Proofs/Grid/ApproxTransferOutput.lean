import Grid.ApproxTransferCore

namespace Grid.Complexity.Row
open Finset
variable {m : ℕ}

theorem extract_output_terms {full : Bool} {r : ℕ} {f : FunctionOn m}
    (p : Fin r → Rule (m + 2) (if full then .S else .R))
    (h : ∀ x, guarded f x ↔ ∃ j, (p j).accepts x) :
    ∀ x, f x ↔ ∃ j, Holds (inside ((p j).term 0)) x := by
  intro x
  have ends (i : Fin r) : ∀ y, (p i).accepts y → bothEnds y :=
    fun y hy => ((h y).mpr ⟨i, hy⟩).1
  have he : f x ↔ ∃ j, (p j).accepts (surround true x) := by
    simpa [guarded, bothEnds] using h (surround true x)
  exact he.trans (exists_congr fun j => (p j).reduce (ends j) x)

/-- A returned rule list gives a DNF of the same length and the stated factor. -/
theorem transfer_output {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hm : approximationThreshold ε ≤ m) {full : Bool} {r : ℕ} {f : FunctionOn m}
    (p : Fin r → Rule (m + 2) (if full then .S else .R))
    (h : ∀ x, guarded f x ↔ ∃ j, (p j).accepts x)
    (hsize : (r : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (1 - ε) * guardedOpt f full) :
    (∀ x, f x ↔ ∃ j, Holds (inside ((p j).term 0)) x) ∧
      (r : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2) * dnfOpt f := by
  refine ⟨extract_output_terms p h, hsize.trans ?_⟩
  rw [guarded_optimum_eq]
  exact mul_le_mul_of_nonneg_right (exponent_transfer hε hε' hm) (Nat.cast_nonneg _)

/-- The only small cases can be solved exactly. The max with one covers the
arity-zero table, for which a factor written as a positive power of zero
would be inappropriate. -/
theorem all_arities_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (f : FunctionOn m) (full : Bool)
    (answer : approximationThreshold ε ≤ m → ∃ k,
      Certificate.Dictionary (cells (m + 2)) full (rowTable (guarded f)) k ∧
      (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (1 - ε) * guardedOpt f full) :
    ∃ k, DNF f k ∧ (k : ℝ) ≤ ((max 1 m : ℕ) : ℝ) ^ (1 - ε / 2) * dnfOpt f := by
  by_cases hm : approximationThreshold ε ≤ m
  · obtain ⟨k, hk, hr⟩ := answer hm
    obtain ⟨hd, hc⟩ := large_arity_transfer hε hε' hm hk hr
    have hm2 : 2 ≤ m := (le_max_left 2 _).trans hm
    have hm1 : 1 ≤ m := Nat.one_le_of_lt hm2
    exact ⟨k, hd, by simpa [max_eq_right hm1] using hc⟩
  · refine ⟨dnfOpt f, dnfOpt_feasible f, ?_⟩
    have hb : (1 : ℝ) ≤ ((max 1 m : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 m
    have hp : (1 : ℝ) ≤ ((max 1 m : ℕ) : ℝ) ^ (1 - ε / 2) :=
      Real.one_le_rpow hb (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (dnfOpt f))

end Grid.Complexity.Row
