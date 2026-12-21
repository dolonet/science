import SwitchLists
import Andreev.Padding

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

/-- The selected switches are the only addresses whose lists can vary. -/
theorem lists_static (P : X → F → F → Prop) (u w : c.switches → Bit)
    (r : K) (hr : ∀ j, c.switchAddress j ≠ r) :
    c.lists P u r = c.lists P w r := by
  have fixed (i : c.checks) (hi : i.val.val = r) :
      zeroExtend c.switches u i = zeroExtend c.switches w i := by
    have h : i ∉ c.switches := fun e => hr ⟨i,e⟩ hi
    rw [zeroExtend_off u h, zeroExtend_off w h]
  ext v
  constructor
  · intro h
    exact ⟨h.1,fun i hi => (h.2 i hi).trans (fixed i hi)⟩
  · intro h
    exact ⟨h.1,fun i hi => (h.2 i hi).trans (fixed i hi).symm⟩

theorem padded_static [DecidableEq K] (Z : Finset K)
    (P : X → F → F → Prop) (u w : c.switches → Bit)
    (r : K) (hr : ∀ j, c.switchAddress j ≠ r) :
    Andreev.paddedRow c.kept Z (c.lists P u) r =
      Andreev.paddedRow c.kept Z (c.lists P w) r := by
  simp only [Andreev.paddedRow,c.lists_static P u w r hr]

end ControlData

#print axioms ControlData.lists_static
#print axioms ControlData.padded_static

end Andreev.Two
