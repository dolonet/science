import PointEpsilon
import PointInputs

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

noncomputable def programScale (s : CircuitSize) : ℝ :=
  ((s.val : ℝ) + 2) * Real.logb 2 ((s.val : ℝ) + 2)

theorem programScale_nonneg (s : CircuitSize) : 0 ≤ programScale s := by
  apply mul_nonneg (by positivity)
  exact Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s.val])

/-- Both bounds use the same constant. The masks in the two machine
statements are fixed before the maps are applied or the table programmed. -/
theorem pointwise :
    ∃ (u : UniversalFamily) (ε : ℝ), 0 < ε ∧
    OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) ∧
    (∀ (K : Type) [Field K] [Fintype K] (k : ℕ), k < Fintype.card K →
      (∀ {s n m : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
        (s : ℝ) ≤ ε * pointBound (Fintype.card K) k →
          Nonempty (ReadableTable K k c.accepted)) ∧
      (∀ s : CircuitSize, programScale s ≤ ε * pointBound (Fintype.card K) k →
        Nonempty (ReadableTable K k (u.circuit s).accepted))) ∧
    (∀ {I : Type} (s : I → WideInput), (∀ i, (s i).Canonical) →
      (∀ i, ((s i).a.s : ℝ) ≤ ε * pointBound (Q (s i).a.f) (s i).cap) →
      ∃ (U : ∀ i, Finset (AdjoinRoot (s i).a.f)) (w : ∀ i, (s i).Table),
        WideInput.Cost (fun i => withRows (s i).raw (s i).a.number (U i)) s w) ∧
    (∀ {I : Type} (s : I → WideFamily u),
      (∀ i, programScale (s i).size ≤ ε * pointBound (Q (s i).f) (s i).k) →
      ∃ (U : ∀ i, Finset (AdjoinRoot (s i).f)) (w : ∀ i, (s i).Table),
        WideFamily.Cost (fun i => (s i).supplied (U i)) s w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨ε,pos,bound⟩ := point_epsilon u
  refine ⟨u,ε,pos,ToProgram.order,?_,?_,?_⟩
  · intro K _ _ k below
    constructor
    · intro s n m hs c hm h
      exact point_field hs c hm K below (bound (Nat.cast_nonneg _) h).1
    · intro s h
      exact point_common u s K below (bound (programScale_nonneg s) h).2
  · intro I s can h
    obtain ⟨U,w,_,cost⟩ := point_single s can (fun i => (bound (Nat.cast_nonneg _) (h i)).1)
    exact ⟨U,w,cost⟩
  · intro I s h
    exact WideFamily.point_cost s (fun i => (bound (programScale_nonneg _) (h i)).2)

#print axioms programScale_nonneg
#print axioms pointwise

end Andreev.Bit
