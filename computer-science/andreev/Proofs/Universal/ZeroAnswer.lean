import ControlData

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)

theorem answer_lift (a : X → F) (u : c.switches → Bit) :
    (∃ Z : Poly K l, c.answer a u = liftPolynomial T c.size Z) ↔ u = 0 := by
  constructor
  · rintro ⟨Z, hZ⟩
    funext j
    have hj := (c.fits a u).2 j.val
    rw [hZ, lift_checks hK T c.size Z j.val.val.property, zeroExtend_on u j] at hj
    exact hj.symm
  · rintro rfl
    obtain ⟨Z, haux, hfirst, hsecond, _⟩ := c.transfer a
    obtain ⟨hf, hs, ha⟩ := S.lift_readings c.size Z
    refine ⟨Z, (c.eq_answer ?_).symm⟩
    constructor
    · refine Prod.ext (hf.trans hfirst) (Prod.ext (ha.trans haux) ?_)
      funext d
      change S.data (3 * l) (liftPolynomial T c.size Z) d = 0
      rw [RowSystem.data_apply, hs, hsecond, c.data]
    · intro i
      rw [map_zero, lift_checks hK T c.size Z i.val.property]
      rfl

theorem answer_zero (a : X → F) (v : Outside T) :
    check hK l T v.val (c.answer a 0) = 0 := by
  obtain ⟨Z, hZ⟩ := (c.answer_lift a 0).2 rfl
  rw [hZ, lift_checks hK T c.size Z v.property]

end ControlData

#print axioms Andreev.Two.ControlData.answer_lift
#print axioms Andreev.Two.ControlData.answer_zero

end Andreev.Two
