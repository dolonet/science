import TraceConverse

namespace Andreev.Cost

open DG285.ProgramCost Polynomial
open Andreev (rootProduct rootProduct_ne_zero natDegree_rootProduct
  eval_rootProduct_eq_zero_iff)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {S : Finset K} {s k : ℕ} {T : Table S s}

/-- A fitted polynomial and unique readout force the cap below the field size. -/
theorem degree_cap_lt_of_fits (hr : UniqueReadout T k) {u x f}
    (hf : ProgramTableFits (k := k) T u x f) : k < Fintype.card K := by
  by_contra h
  let g := rootProduct (Finset.univ : Finset K)
  have hg : g.natDegree ≤ k := by
    simpa [g, natDegree_rootProduct] using Nat.le_of_not_gt h
  let p : Andreev.Projection.BoundedPolynomial K k :=
    ⟨f.val + g, (natDegree_add_le_of_le f.property hg).trans_eq (max_self k)⟩
  have he (z : K) : p.val.eval z = f.val.eval z := by
    change (f.val + g).eval z = f.val.eval z
    rw [eval_add, (eval_rootProduct_eq_zero_iff Finset.univ z).mpr (Finset.mem_univ _),
      add_zero]
  have hp : ProgramTableFits T u x p :=
    ⟨fun z hz => by rw [he]; exact hf.1 z hz,
      fun i => by rw [he]; exact hf.2.1 i,
      fun z => by rw [he]; exact hf.2.2 z⟩
  have hz : f.val + g = f.val + 0 := by
    simpa [p] using congrArg Subtype.val (hr u x hp hf)
  exact rootProduct_ne_zero Finset.univ (add_left_cancel hz)

/-- One constant-true node suffices to obtain a fitted zero input. -/
theorem degree_cap_lt_of_universal (hu : Universal T k) (hs : 1 ≤ s)
    (hr : UniqueReadout T k) : k < Fintype.card K := by
  obtain ⟨c, hc⟩ := start_true 0
  obtain ⟨u, hu'⟩ := hu c hs (Nat.zero_le s)
  obtain ⟨f, hf⟩ := (hu' (fun _ => false)).mpr ⟨hc _, fun _ _ => rfl⟩
  exact degree_cap_lt_of_fits hr hf

/-- The trace converse with the degree cap deduced from universality and uniqueness. -/
theorem trace_converse_of_unique (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      (1 - ε) * s * Real.logb 2 s ≤ S.card ∧
      (Covering T → UniqueReadout T k →
        (1 - ε) * s * Real.logb 2 s ≤ (Fintype.card K : ℝ) - k - 1) := by
  obtain ⟨N, hN⟩ := trace_converse ε he
  refine ⟨max 1 N, ?_⟩
  intro s k K _ _ _ S T hs hu
  obtain ⟨switches, gap⟩ := hN T ((le_max_right _ _).trans hs) hu
  exact ⟨switches, fun hc hr =>
    gap (degree_cap_lt_of_universal hu ((le_max_left _ _).trans hs) hr) hc hr⟩

#print axioms Andreev.Cost.degree_cap_lt_of_fits
#print axioms Andreev.Cost.degree_cap_lt_of_universal
#print axioms Andreev.Cost.trace_converse_of_unique

end Andreev.Cost
