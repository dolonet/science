import LinearTable

namespace Andreev.Trace

open Polynomial FiniteDimensional Andreev.CubicFiber

/-- Preselect forbidden denominators before the greedy construction. -/
theorem avoiding_basis {K I J T F Y : Type} [Field K] [Fintype K] [Fintype I] [Fintype J] [Fintype T]
    [Field F] [Algebra F K] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {x : T → K} (l : SideData (I := I) x) (r : SideData (I := J) x)
    (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ) (ban : Finset K[X])
    (room : 3 * (max (Fintype.card I) (Fintype.card J) + ban.card +
      finrank F (labels F Y l.i r.i)) ≤ 2 * Fintype.card K - 2) :
    let U := labels F Y l.i r.i
    ∃ f : Fin (finrank F U) → {z : Fraction x ℓ U // z.q ∉ ban},
      Function.Injective (fun i => (f i).val.q) ∧
      ∃ e : (Fin (finrank F U) → F) ≃ ↥U,
        ∀ b, (e b).val = ∑ i, b i • (f i).val.col := by
  classical
  intro U
  let A := {z : Fraction x ℓ U // z.q ∉ ban}
  let col (a : A) := a.val.col
  let den (a : A) := a.val.q
  apply greedy_basis U den col
  intro S hS
  have bound := Finset.card_union_le ban S
  have eq : col '' {a : A | den a ∉ S} = Fraction.col '' {z : Fraction x ℓ U | z.q ∉ ban ∪ S} := by
    ext _
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val,fun h => (Finset.mem_union.mp h).elim a.property ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,fun h => ha (Finset.mem_union_left _ h)⟩,fun h => ha (Finset.mem_union_right _ h),rfl⟩
  rw [eq]
  change S.card < finrank F (labels F Y l.i r.i) at hS
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨z,_,rfl⟩
    exact z.mem
  · exact sup_le (side_span l ℓ hs U le_sup_left (ban ∪ S) (by omega))
      (side_span r ℓ hs U le_sup_right (ban ∪ S) (by omega))

#print axioms Andreev.Trace.avoiding_basis

end Andreev.Trace
