import Grid.ComplexityGridMin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Grid.Complexity.Row
open Finset
variable {m : ℕ}

theorem dnf_exact_rows (f : FunctionOn m) : DNF f (2 ^ m) := by
  classical
  let e := Fintype.equivFin {x // f x}
  refine ⟨ones f, ones_bound f, fun i j => some ((e.symm i).val j), ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨e ⟨x, hx⟩, ?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    intro i c h
    exact (Option.some.inj h)
  · rintro ⟨i, hi⟩
    have eq : (e.symm i).val = x := funext fun j => (hi j _ rfl).symm
    exact eq ▸ (e.symm i).property

noncomputable def dnfOpt (f : FunctionOn m) : ℕ := by
  classical
  exact Nat.find ⟨2 ^ m, dnf_exact_rows f⟩

noncomputable def guardedOpt (f : FunctionOn m) (full : Bool) : ℕ := by
  classical
  exact Nat.find ⟨2 ^ m, (finite_minDNF f _ full).mpr (dnf_exact_rows f)⟩

theorem dnfOpt_feasible (f : FunctionOn m) : DNF f (dnfOpt f) := by
  classical
  exact Nat.find_spec _

theorem dnfOpt_minimal {f : FunctionOn m} {k : ℕ} (h : DNF f k) : dnfOpt f ≤ k := by
  classical
  exact Nat.find_min' _ h

theorem dnfOpt_le_table (f : FunctionOn m) : dnfOpt f ≤ 2 ^ m :=
  dnfOpt_minimal (dnf_exact_rows f)

theorem guarded_optimum_eq (f : FunctionOn m) (full : Bool) : guardedOpt f full = dnfOpt f := by
  classical
  apply le_antisymm
  · exact Nat.find_min' _ ((finite_minDNF f _ full).mpr (dnfOpt_feasible f))
  · exact dnfOpt_minimal ((finite_minDNF f _ full).mp (Nat.find_spec _))

theorem guarded_input_size (m : ℕ) :
    Fintype.card (Image (m + 2)) = 4 * Fintype.card (Image m) := by
  rw [table_card, table_card, pow_add]
  ring

/-- An explicit finite threshold for the exponent transfer. -/
noncomputable def approximationThreshold (ε : ℝ) : ℕ :=
  max 2 ⌈(2 : ℝ) ^ (2 / ε)⌉₊

theorem exponent_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {m : ℕ} (hm : approximationThreshold ε ≤ m) :
    ((m + 2 : ℕ) : ℝ) ^ (1 - ε) ≤ (m : ℝ) ^ (1 - ε / 2) := by
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hmR : (2 : ℝ) ^ (2 / ε) ≤ m := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hm))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have half_pos : 0 ≤ ε / 2 := by positivity
  have alpha : 0 ≤ 1 - ε := by linarith
  have shrink : (2 : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
    have mono := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (2 / ε)) hmR half_pos
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at mono
    have e : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    simpa [e] using mono
  have hstrong : (((m + 2 : ℕ) : ℝ)) ≤ 2 * m := by
    have hh : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    push_cast
    linarith
  calc
    ((m + 2 : ℕ) : ℝ) ^ (1 - ε) ≤ (2 * (m : ℝ)) ^ (1 - ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hstrong alpha
    _ = (2 : ℝ) ^ (1 - ε) * (m : ℝ) ^ (1 - ε) := Real.mul_rpow (by norm_num) hm0
    _ ≤ 2 * (m : ℝ) ^ (1 - ε) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm0 _)
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show 1 - ε ≤ 1 by linarith)
    _ ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (1 - ε) :=
      mul_le_mul_of_nonneg_right shrink (Real.rpow_nonneg hm0 _)
    _ = (m : ℝ) ^ (1 - ε / 2) := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [← Real.rpow_add hmpos]
      congr 1
      ring

theorem large_arity_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hm : approximationThreshold ε ≤ m) {f : FunctionOn m} {full : Bool} {k : ℕ}
    (hk : Certificate.Dictionary (cells (m + 2)) full (rowTable (guarded f)) k)
    (happrox : (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ (1 - ε) * guardedOpt f full) :
    DNF f k ∧ (k : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2) * dnfOpt f := by
  refine ⟨(finite_minDNF f k full).mp hk, happrox.trans ?_⟩
  rw [guarded_optimum_eq]
  exact mul_le_mul_of_nonneg_right (exponent_transfer hε hε' hm) (Nat.cast_nonneg _)

/-- Finite exhaustive search for the bounded arity branch needs only the indicated
term arrays. For arity zero the optimum is returned exactly as well. -/
theorem small_arity_exact (f : FunctionOn m) {M : ℕ} (h : m < M) :
    ∃ k ≤ 2 ^ M, DNF f k ∧ ∀ l, DNF f l → k ≤ l := by
  exact ⟨dnfOpt f, (dnfOpt_le_table f).trans (pow_le_pow_right (by decide) h.le),
    dnfOpt_feasible f, fun _ => dnfOpt_minimal⟩

end Grid.Complexity.Row
