import TraceTable
import ReadableTable

namespace Andreev.Cost

open Andreev.Bit Andreev.Network Andreev.Projection DG29.TraceControls

/-- A trace table without switches gives a readable table with singleton data lists. -/
theorem single_table {K : Type} [Field K] [Algebra Bit K] {n k : ℕ}
    {P : (Fin n → Bool) → Prop}
    (T : TraceTable K (Fin 0) n k (fun _ x => P x)) :
    ∃ R : ReadableTable K k P, ∀ i b, (R.symbols i b).card = 1 := by
  classical
  let M := fun r y => decide (y ∈ T.rows 0 r)
  let e : {f : BoundedPolynomial K k // ∀ r, M r (f.val.eval r) = true} ≃
      {f : BoundedPolynomial K k // ∀ r, f.val.eval r ∈ T.rows 0 r} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro f; simp [M])
  refine ⟨{
    matrix := M
    address := T.address
    symbols := fun i b => {T.label i b}
    partition := ?_
    disjoint := ?_
    equiv := e.trans (T.equiv 0)
    reads := ?_
  }, ?_⟩
  · intro i y
    simpa [M, Bool.exists_bool] using T.data 0 i y
  · intro i
    exact Finset.disjoint_singleton.mpr (fun h => Bool.false_ne_true (T.distinct i h))
  · intro f i
    exact Finset.mem_singleton.mpr (T.reads 0 (e f) i)
  · intro i b
    exact Finset.card_singleton _

end Andreev.Cost

#print axioms Andreev.Cost.single_table
