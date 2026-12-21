import NeighborControls
import LinearAnswer
import ZeroAnswer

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

noncomputable def outsideRule (v : Outside T) : (c.switches → Bit) →ₗ[Bit] Bit :=
  (check hK l T v.val).comp c.response

/-- This also covers the external addresses omitted from the chosen basis. -/
theorem outside_eq (v : Outside T) {a : X → F} {u : c.switches → Bit}
    {U : Poly K (3*l)} (h : c.Fits a u U) :
    check hK l T v.val U = c.outsideRule v u := by
  rw [c.eq_answer h,c.answer_split,map_add,c.answer_zero a v,zero_add]
  rfl

theorem excludes (v : Outside T) {u : c.switches → Bit} (h : c.outsideRule v u ≠ 0)
    (a : X → F) :
    ¬ ∃ U, c.Fits a u U ∧ check hK l T v.val U = 0 := by
  rintro ⟨U,fit,h0⟩
  exact h ((c.outside_eq v fit).symm.trans h0)

theorem switch_planes (j : c.switches) (b : Bit) :
    finrank Bit ↥(LinearMap.ker (symbolCheck hK T j.val.val.val)) + 1 = 2*m ∧
    ∃ z, ∀ t : K, symbolCheck hK T j.val.val.val t = b ↔
      t - z ∈ LinearMap.ker (symbolCheck hK T j.val.val.val) :=
  symbolCheck_hyperplanes hK _ (c.both j) b

theorem program_for (a : X → F) (z : B → Bit) :
    S.readout (3*l) coord π (c.answer a (c.shift.symm z)) =
      (fun j => coord (M a (S.site (.inr (π j).1))) (π j).2) + z := by
  have fit := c.fits a (c.shift.symm z)
  rw [c.offset a (c.shift.symm z) _ fit.1 fit.2,c.shift.apply_symm_apply]

end ControlData

#print axioms ControlData.outside_eq
#print axioms ControlData.excludes
#print axioms ControlData.switch_planes
#print axioms ControlData.program_for

end Andreev.Two
