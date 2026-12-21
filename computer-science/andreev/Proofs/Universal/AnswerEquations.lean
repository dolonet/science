import ReadingBits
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

/-- The binary coordinates of the internal constraints and selected external checks. -/
noncomputable def equations : Poly K (3 * l) →ₗ[Bit]
    (((X × Fin m ⊕ Y × Fin m ⊕ D × Fin m) ⊕ c.checks) → Bit) :=
  LinearMap.pi fun
    | .inl j => (LinearMap.proj j).comp
      ((readingBits X Y D coord).comp ((S.constraints (3 * l)).restrictScalars Bit))
    | .inr i => check hK l T i.val.val

/-- The prescribed first readings and the switch settings extended by zero. -/
noncomputable def target (v : X → F) (u : c.switches → Bit) :
    ((X × Fin m ⊕ Y × Fin m ⊕ D × Fin m) ⊕ c.checks) → Bit :=
  Sum.elim (readingBits X Y D coord (v, 0, 0)) (zeroExtend c.switches u)

theorem equations_iff (v : X → F) (u : c.switches → Bit) (U : Poly K (3 * l)) :
    c.equations U = c.target v u ↔ U = c.answer v u := by
  constructor
  · intro h
    apply c.eq_answer
    refine ⟨readingBits_injective X Y D coord ?_, ?_⟩
    · exact funext fun j => congrFun h (.inl j)
    · exact fun i => congrFun h (.inr i)
  · rintro rfl
    obtain ⟨hread, hchecks⟩ := c.fits v u
    funext j
    cases j with
    | inl j =>
      change readingBits X Y D coord (S.constraints (3 * l) (c.answer v u)) j =
        readingBits X Y D coord (v, 0, 0) j
      rw [hread]
    | inr i => exact hchecks i

end ControlData

#print axioms Andreev.Two.ControlData.equations
#print axioms Andreev.Two.ControlData.target
#print axioms Andreev.Two.ControlData.equations_iff

end Andreev.Two
