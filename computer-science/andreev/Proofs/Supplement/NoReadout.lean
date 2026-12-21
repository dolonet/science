import ParityOrder
import OptimalFields

namespace Andreev.Modular

open Andreev.Network Andreev.Cost Andreev.Projection DG285.Plane

/-- Tables with no required readout. A circuit on n bits takes m visible
bits and n-m witness bits. Each retained sign occurs once. -/
theorem hidden_order :
    ∃ D : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      ∃ (K : Type) (_ : Field K) (_ : Fintype K),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        ∀ {n g m : ℕ} (c : RawCircuit n g), g ≤ s → ∀ h : m ≤ n,
          ∃ T : K × K → Literal m,
            (∀ i b, Fintype.card {u // T u = .inr (i,b)} = 1) ∧
            Answers T (johnson (Fintype.card K)) h c ∧
            ∀ z, Nonempty ({f : BoundedPolynomial K (johnson (Fintype.card K)) // Holds T z f} ≃
              {x // c.accepted x ∧ Extends h z x}) := by
  obtain ⟨D,_,pos,hD⟩ := optimal_fields.1
  refine ⟨D,pos,fun s hs => ?_⟩
  obtain ⟨K,field,finite,_,_,size,all,_⟩ := hD s hs
  refine ⟨K,field,finite,size,?_⟩
  intro n g m c hg h
  obtain ⟨t,one⟩ := all c hg
  exact ⟨fun u => hide h (literal t u), fun i b => (hide_count t h i b).trans (one _ _),
    witness_exists t h, fun z => ⟨witness_equiv t h z⟩⟩

/-- Matching order bounds. The hard instance has no hidden witness bits. -/
theorem no_readout (H : ℕ) (pos : 1 ≤ H) :
    ∃ D : ℕ, 0 < D ∧ ∀ s : ℕ, D ≤ s →
      (∃ (K : Type) (_ : Field K) (_ : Fintype K),
        (Fintype.card K : ℝ) ≤ D * (s : ℝ)^2 * Real.logb 2 s ∧
        ∀ {n g m : ℕ} (c : RawCircuit n g), g ≤ s → ∀ h : m ≤ n,
          ∃ T : K × K → Literal m, Copies T H ∧ Answers T (johnson (Fintype.card K)) h c) ∧
      (∃ n g : ℕ, g ≤ s ∧ ∃ c : RawCircuit n g,
        ∀ {K : Type} [Field K] [Fintype K] (T : K × K → Literal n),
          Copies T H → Answers T (johnson (Fintype.card K)) le_rfl c →
          (s : ℝ)^2 * Real.logb 2 s <
            32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2) := by
  obtain ⟨D,_,hD⟩ := hidden_order
  refine ⟨max D 64,by omega,fun s hs => ?_⟩
  obtain ⟨large,sixty⟩ := max_le_iff.mp hs
  obtain ⟨K,field,finite,size,all⟩ := hD s large
  obtain ⟨n,g,hg,c,low⟩ := parity_order sixty
  refine ⟨⟨K,field,finite,size.trans ?_,?_⟩,⟨n,g,hg,c,fun T => low T H pos⟩⟩
  · have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (show 1 ≤ s by omega) : (1:ℝ) ≤ s)
    gcongr
    exact le_max_left _ _
  · intro a b m u hu h
    obtain ⟨T,one,ok,_⟩ := all u hu h
    exact ⟨T, fun i r => (one i r).le.trans pos,ok⟩

#print axioms hidden_order
#print axioms no_readout

end Andreev.Modular
