import Grid.ApproxRunMeter
import Grid.ApproxRunSmall

/-! Composition from the original truth-table bits to an equivalent
printed DNF. The only parameter that can optimize unbounded inputs
is the supplied row-template algorithm. -/
namespace Grid.ApproxRun
open Complexity

abbrev Runner := List Bool → Option (List Bool) × ℕ

def Best (T : Truth) (full : Bool) (k : ℕ) : Prop :=
  Complexity.Dictionary (mode full) T.meaning k ∧
    ∀ q, Complexity.Dictionary (mode full) T.meaning q → k ≤ q

/-- The optimizer domain consists of positive-length rows. The
ordinary DNF target retains truth tables with zero variables. -/
def TemplateApprox (full : Bool) (ε : ℝ) (solve : Runner) : Prop :=
  ∀ (T : Truth), 0 < T.arity → ∀ k, Best T full k →
    ∃ raw ts, (solve T.bits).1 = some raw ∧ readTemplates T.arity raw = some ts ∧
      Feasible T full ts ∧ (ts.length : ℝ) ≤ (T.arity : ℝ)^(1-ε)*(k : ℝ)

def DnfApprox (δ : ℝ) (solve : Runner) : Prop :=
  ∀ T : Truth, ∃ out r, (solve T.bits).1 = some out ∧ Printed T out r ∧
    (r : ℝ) ≤ ((max 1 T.arity : ℕ) : ℝ)^(1-δ)*(Row.dnfOpt T.meaning : ℝ)

theorem guard_best (T : Truth) (full : Bool) :
    Best (guardTable T) full (Row.guardedOpt T.meaning full) := by
  have hn : mode full ≠ .I := by cases full <;> decide
  have hh : (guardTable T).meaning = guarded T.meaning :=
    funext (fun x => propext (guard_meaning T x))
  rw [Row.guarded_optimum_eq]
  have equiv (k : ℕ) : Complexity.Dictionary (mode full) (guardTable T).meaning k ↔ DNF T.meaning k := by
    rw [hh]
    exact proposition17_reduction T.meaning k hn
  exact ⟨(equiv _).mpr (Row.dnfOpt_feasible _),fun k hk => Row.dnfOpt_minimal ((equiv k).mp hk)⟩

def inputCharge (L : ℕ) := 8*(L+1)^2

def runTruth (cap : ℕ) (C : Catalogue) (solve : Runner) (T : Truth) :
    Option (List Bool) × ℕ :=
  if T.arity < cap then lookup T.bits C
  else
    let g := guardMeter T
    let a := solve g.1.bits
    match a.1 with
    | none => (none,g.2+a.2+1)
    | some raw =>
      let b := extractMeter T.arity raw
      (b.1,g.2+a.2+b.2+1)

def transfer (cap : ℕ) (C : Catalogue) (solve : Runner) : Runner := fun bits =>
  match readTruth bits with
  | none => (none,inputCharge bits.length)
  | some T =>
    let r := runTruth cap C solve T
    (r.1,inputCharge bits.length+r.2)

theorem transfer_value (cap : ℕ) (C : Catalogue) (solve : Runner) (T : Truth) :
    (transfer cap C solve T.bits).1 = (runTruth cap C solve T).1 := by
  rw [transfer,(readTruth_exact T.bits T).mpr rfl]

theorem transfer_approx {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {cap : ℕ} (hcap : Row.approximationThreshold ε ≤ cap)
    (C : Catalogue) (hc : ExactOn cap C) (full : Bool) (solve : Runner)
    (hs : TemplateApprox full ε solve) : DnfApprox (ε/2) (transfer cap C solve) := by
  intro T
  by_cases hm : T.arity < cap
  · obtain ⟨out,ho,hq⟩ := hc T hm
    refine ⟨out,Row.dnfOpt T.meaning,?_,hq,?_⟩
    · rw [transfer_value,runTruth,if_pos hm]
      exact ho
    · have hbase : (1 : ℝ) ≤ ((max 1 T.arity : ℕ) : ℝ) := by
        exact_mod_cast le_max_left 1 T.arity
      have hh := Real.one_le_rpow hbase (by linarith : 0 ≤ 1-ε/2)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (Row.dnfOpt T.meaning))
  · have hh : Row.approximationThreshold ε ≤ T.arity := hcap.trans (Nat.le_of_not_gt hm)
    have hm' : 1 ≤ T.arity := (by decide : 1 ≤ 2).trans ((le_max_left ..).trans hh)
    have hp : 0 < (guardTable T).arity := by rw [guard_arity]; omega
    obtain ⟨raw,ts,hoa,hparse,hf,hr⟩ :=
      hs (guardTable T) hp (Row.guardedOpt T.meaning full) (guard_best T full)
    obtain ⟨out,ho,hq⟩ := extract_correct T full raw ts hparse hf
    refine ⟨out,ts.length,?_,hq,?_⟩
    · rw [transfer_value,runTruth,if_neg hm]
      have hsolve : (solve (guardMeter T).1.bits).1 = some raw := hoa
      simp only [hsolve,extractMeter_value,ho]
    · change (ts.length : ℝ) ≤ ((T.arity+2 : ℕ) : ℝ)^(1-ε)*
          (Row.guardedOpt T.meaning full : ℝ) at hr
      rw [Row.guarded_optimum_eq] at hr
      rw [max_eq_right hm']
      exact hr.trans (mul_le_mul_of_nonneg_right (Row.exponent_transfer hε hε' hh)
        (Nat.cast_nonneg (Row.dnfOpt T.meaning)))

end Grid.ApproxRun
