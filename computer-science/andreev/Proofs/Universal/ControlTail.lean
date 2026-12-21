import ZeroAnswer

namespace Andreev.Two.ControlData

open DG29.TraceControls

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}
  {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)

/-- For a passing polynomial, its square-root samples on the internal
addresses come from a polynomial of degree below `l` exactly at program zero. -/
theorem root_samples_iff {a : X → F} {u : c.switches → Bit} {U : Poly K (3 * l)}
    (fit : c.Fits a u U) :
    (∃ Z : Poly K l, ∀ t ∈ T, Z.val.eval t = squareRoot (U.val.eval t)) ↔ u = 0 := by
  constructor
  · rintro ⟨Z, agrees⟩
    have at_site (x : X) :
        rootSample (3 * l) (S.siteAddress x) U = Z.val.eval (S.siteAddress x) :=
      (agrees _ (S.address (.inl x)).property).symm
    have first : S.polyFirst Z.val = a :=
      (funext fun x => congrArg (fun value => (S.readings x value).1) (at_site x).symm).trans
        (congrArg Prod.fst fit.1)
    have auxiliary : S.polyAuxiliary Z.val = 0 :=
      (funext fun y => congrArg (S.auxiliary y)
        (agrees _ (S.address (.inr y)).property)).trans
        (congrArg (fun readings => readings.2.1) fit.1)
    obtain ⟨Z₀, _, _, second, unique⟩ := c.transfer a
    have hZ : Z = Z₀ := unique Z auxiliary first
    have readout : S.readout (3 * l) coord π U =
        (fun j => coord (M a (S.site (.inr (π j).1))) (π j).2) := by
      funext j
      rw [RowSystem.readout_apply]
      let x := S.site (.inr (π j).1)
      change coord (S.readings x (rootSample (3 * l) (S.siteAddress x) U)).2 (π j).2 = _
      rw [at_site, ← RowSystem.polySecond, hZ, second]
    have offset := c.offset a u U fit.1 fit.2
    rw [readout] at offset
    apply c.shift.injective
    rw [map_zero]
    exact add_left_cancel (by simpa only [add_zero] using offset.symm)
  · rintro rfl
    obtain ⟨Z, hZ⟩ := (c.answer_lift a 0).2 rfl
    refine ⟨Z, fun t ht => ?_⟩
    rw [c.eq_answer fit, hZ]
    exact (lift_rootSample T c.size Z ht).symm

end Andreev.Two.ControlData

#print axioms Andreev.Two.ControlData.root_samples_iff
