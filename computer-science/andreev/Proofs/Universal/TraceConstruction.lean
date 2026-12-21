import TraceRange
import TraceReal

namespace Andreev.Bit

open DG29.TraceControls

universe u

/-- The universal construction of Theorem 3. Constants are chosen before
the field, the family of input words and the size and degree budgets. -/
theorem trace_construction :
    ∃ C B : ℕ, 0 < C ∧
    ∀ {I : Type u} {A : Type} [Fintype A] {x : I → List A}
      {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
      {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ},
      FieldTime x k → ∀ (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit),
      WordTime x (fun i => marks (s i)) → WordTime x (fun i => marks (cap i)) →
      (∀ i, 2 ≤ s i) →
      (∀ i, (C : ℝ) * s i ≤ min (cap i : ℝ) (Real.sqrt (Fintype.card (K i)))) →
      (∀ i, (C : ℝ) * s i * Real.logb 2 (s i) ≤ (Fintype.card (K i) : ℝ) - cap i) →
      letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
      letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
      ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
        ∀ i, (r i).Small B ∧
          (s i : ℝ) * Real.logb 2 (s i) ≤ (r i).index.size ∧
          ((r i).index.size : ℝ) ≤ 20480 * s i * Real.logb 2 (s i) := by
  obtain ⟨v⟩ := universal_circuit
  obtain ⟨B,hB⟩ := panel_linear
  refine ⟨2 * traceConstant v, max B v.linear, by unfold traceConstant; positivity, ?_⟩
  intro I A _ x K _ _ k m s cap h card num ss caps hs wide gap
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
  have bound := fun i => trace_real_params (hs i) (card i) (wide i) (gap i)
  obtain ⟨r,time,ok⟩ := v.traceRange hB h card num ss caps hs
    (fun i => (bound i).1) (fun i => (bound i).2.1) (fun i => (bound i).2.2)
  exact ⟨r,time,fun i => ⟨(ok i).1, trace_real_count (hs i) (ok i).2.1 (ok i).2.2⟩⟩

#print axioms trace_construction

end Andreev.Bit
