import CostCatalogue
import TraceOrder
import ScalarBits

namespace Andreev.Cost

open Andreev.Bit Andreev.Network Andreev.Projection DG29.TraceControls

/-- Reindex the trace switches and use their binary fibers as the switch lists. -/
theorem trace_catalogue {K : Type} [Field K] [Fintype K] [Algebra Bit K] {k s B : ℕ}
    (r : TraceSolution K s k) (h : r.Small B) :
    ∃ t : Catalogue K k s r.index.size B, t.SingleData ∧
      ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true := by
  classical
  let prog (u : Fin r.index.size → Bool) (w : r.W) := scalarBit (u (r.index.elem.symm w))
  let M (u : Fin r.index.size → Bool) (z y : K) := decide (y ∈ r.table.rows (prog u) z)
  let e (u : Fin r.index.size → Bool) :
      {f : BoundedPolynomial K k // ∀ z, M u z (f.val.eval z) = true} ≃ r.Fit (prog u) :=
    Equiv.subtypeEquiv (Equiv.refl _) (by intro f; simp [M, TraceSolution.Fit])
  let R (u : Fin r.index.size → Bool) : ReadableTable K k (r.accepts (prog u)) := {
    matrix := M u
    address := r.table.address
    symbols := fun i b => {r.table.label i b}
    partition := by
      intro i y
      simpa [M, Bool.exists_bool] using r.table.data (prog u) i y
    disjoint := fun i =>
      Finset.disjoint_singleton.mpr (fun he => Bool.false_ne_true (r.table.distinct i he))
    equiv := (e u).trans (r.table.equiv (prog u))
    reads := fun f i => Finset.mem_singleton.mpr (r.table.reads (prog u) (e u f) i)
  }
  let L (j : Fin r.index.size) (b : Bool) :=
    Finset.univ.filter (fun y : K => r.table.plane (r.index.elem j) y = scalarBit b)
  have memL (j : Fin r.index.size) (b : Bool) (y : K) :
      y ∈ L j b ↔ r.table.plane (r.index.elem j) y = scalarBit b := by simp [L]
  refine ⟨{
    pred := fun u => r.accepts (prog u)
    read := R
    address := fun _ _ => rfl
    labels := fun _ _ => rfl
    switch := r.index.elem.toEmbedding.trans r.table.switch
    separate := fun _ i j => r.table.separate i (r.index.elem j)
    lists := L
    disjoint := ?_
    control := ?_
    fixed := ?_
    small := fun u => h (prog u)
    realizes := ?_
  }, ?_, ?_⟩
  · intro j
    apply Finset.disjoint_left.mpr
    intro y hfalse htrue
    have left := (memL j false y).mp hfalse
    have right := (memL j true y).mp htrue
    exact Bool.false_ne_true (scalarBit.injective (left.symm.trans right))
  · intro u j y
    change M u (r.table.switch (r.index.elem j)) y = true ↔ y ∈ L j (u j)
    dsimp only [M]
    rw [decide_eq_true_eq, r.table.control, memL]
    simp [prog]
  · intro u v z hz
    change M u z = M v z
    have hr := r.table.fixed (prog u) (prog v) z (fun w => by
      simpa using hz (r.index.elem.symm w))
    funext y
    simp [M, hr]
  · intro n g c hg hn
    let u : Fin r.index.size → Bool := fun j => scalarBit.symm (r.compile c hg (r.index.elem j))
    have hu : prog u = r.compile c hg := by
      funext w
      simp [prog, u]
    exact ⟨u, fun x => by
      change r.accepts (prog u) x ↔ padded hn c.accepted x
      rw [hu]
      exact r.correct c hg hn x⟩
  · intro _ i b
    exact Finset.card_singleton _
  · intro j y
    change y ∈ L j false ∨ y ∈ L j true
    apply (Bool.exists_bool (p := fun b => y ∈ L j b)).mp
    exact ⟨scalarBit.symm (r.table.plane (r.index.elem j) y),
      (memL j _ y).mpr (scalarBit.apply_symm_apply _).symm⟩

end Andreev.Cost

#print axioms Andreev.Cost.trace_catalogue
