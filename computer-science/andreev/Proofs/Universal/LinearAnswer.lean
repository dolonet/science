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

theorem answer_add (a b : X → F) (u v : c.switches → Bit) :
    c.answer (a + b) (u + v) = c.answer a u + c.answer b v := by
  obtain ⟨ha, hu⟩ := c.fits a u
  obtain ⟨hb, hv⟩ := c.fits b v
  symm
  apply c.eq_answer
  constructor
  · rw [map_add, ha, hb]
    simp
  · intro i
    rw [map_add, hu i, hv i, map_add]
    rfl

theorem answer_smul (t : Bit) (a : X → F) (u : c.switches → Bit) :
    c.answer (t • a) (t • u) = t • c.answer a u := by
  obtain ⟨ha, hu⟩ := c.fits a u
  symm
  apply c.eq_answer
  constructor
  · rw [map_smul, ha]
    simp
  · intro i
    rw [map_smul, hu i, map_smul]
    rfl

noncomputable def response : (c.switches → Bit) →ₗ[Bit] Poly K (3 * l) where
  toFun := c.answer 0
  map_add' u v := by simpa only [zero_add] using c.answer_add 0 0 u v
  map_smul' t u := by simpa only [smul_zero] using c.answer_smul t 0 u

theorem answer_split (a : X → F) (u : c.switches → Bit) :
    c.answer a u = c.answer a 0 + c.response u := by
  change c.answer a u = c.answer a 0 + c.answer 0 u
  simpa only [add_zero, zero_add] using c.answer_add a 0 0 u

end ControlData

#print axioms ControlData.answer_add
#print axioms ControlData.answer_smul
#print axioms ControlData.response
#print axioms ControlData.answer_split

end Andreev.Two
