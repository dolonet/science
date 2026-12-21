import KeptChecks
import RootLists

namespace Andreev.Two

open DG29.TraceControls FiniteDimensional

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)
  (P : X → F → F → Prop) (u : c.switches → Bit)

/-- The only added restrictions are the selected checks. -/
def lists (r : K) : Set K := {v |
  v ∈ localLists S squareRoot (requireData S P) r ∧
  ∀ j : c.checks, j.val.val = r → symbolCheck hK T r v = zeroExtend c.switches u j}

theorem mem_lists_inner {r : K} (hr : r ∈ T) (v : K) :
    v ∈ c.lists P u r ↔ v ∈ localLists S squareRoot (requireData S P) r :=
  ⟨And.left,fun h => ⟨h,fun j eq => (j.val.property (eq.symm ▸ hr)).elim⟩⟩

theorem mem_lists_check (j : c.checks) (v : K) :
    v ∈ c.lists P u j.val.val ↔
      symbolCheck hK T j.val.val v = zeroExtend c.switches u j := by
  refine ⟨fun h => h.2 j rfl, fun h => ⟨mem_local_outside _ _ _ j.val.property _, ?_⟩⟩
  intro i hi
  have he : i = j := c.checkAddress.injective hi
  exact he.symm ▸ h

theorem mem_lists_switch (j : c.switches) (v : K) :
    v ∈ c.lists P u (c.switchAddress j) ↔
      symbolCheck hK T (c.switchAddress j) v = u j := by
  exact (c.mem_lists_check P u j.val v).trans (by rw [zeroExtend_on]; rfl)

theorem mem_lists_free {r : K} (hr : r ∉ c.kept) (v : K) :
    v ∈ c.lists P u r :=
  ⟨mem_local_outside _ _ _ (fun h => hr ((c.mem_kept _).mpr (.inl h))) _,
   fun j eq => (hr ((c.mem_kept _).mpr (.inr ⟨j,eq⟩))).elim⟩

end ControlData

#print axioms ControlData.mem_lists_inner
#print axioms ControlData.mem_lists_check
#print axioms ControlData.mem_lists_switch
#print axioms ControlData.mem_lists_free

end Andreev.Two
