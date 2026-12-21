import SwitchLists

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}

private theorem controlled_pass (c : ControlData S l hK M coord π)
    (P : X → F → F → Prop) (u : c.switches → Bit) (U : Poly K (3 * l)) :
    (∀ r ∈ c.kept, U.val.eval r ∈ c.lists P u r) ↔
      (∀ x, P x (S.first (3 * l) U x) (S.second (3 * l) U x)) ∧
        c.Fits (S.first (3 * l) U) u U := by
  constructor
  · intro pass
    have inner : ∀ r ∈ T, U.val.eval r ∈ localLists S squareRoot (requireData S P) r :=
      fun r hr => (c.mem_lists_inner P u hr _).mp (pass r ((c.mem_kept r).mpr (.inl hr)))
    obtain ⟨localOK, aux, data⟩ := (pass_root_data S P (3 * l) U).mp inner
    refine ⟨localOK, ?_, ?_⟩
    · change (S.first (3 * l) U, S.auxChecks (3 * l) U, S.data (3 * l) U) = _
      rw [aux, data]
    · intro j
      exact (c.mem_lists_check P u j _).mp (pass _ ((c.mem_kept _).mpr (.inr ⟨j, rfl⟩)))
  · rintro ⟨localOK, constraints, checks⟩ r hr
    rcases (c.mem_kept r).mp hr with inner | ⟨j, rfl⟩
    · have aux : S.auxChecks (3 * l) U = 0 := congrArg (fun p => p.2.1) constraints
      have data : S.data (3 * l) U = 0 := congrArg (fun p => p.2.2) constraints
      exact (c.mem_lists_inner P u inner _).mpr
        ((pass_root_data S P (3 * l) U).mpr ⟨localOK, aux, data⟩ r inner)
    · exact (c.mem_lists_check P u j _).mpr (checks j)

/-- First readings and the prescribed answer are inverse on the locally passing objects. -/
theorem controlled_local (c : ControlData S l hK M coord π)
    (P : X → F → F → Prop) (u : c.switches → Bit) :
    ∃ e : {U : Poly K (3 * l) // ∀ r ∈ c.kept, U.val.eval r ∈ c.lists P u r} ≃
        {a : X → F // ∀ x, P x (a x) (S.second (3 * l) (c.answer a u) x)},
      (∀ U, (e U).val = S.first (3 * l) U.val) ∧ (∀ a, (e.symm a).val = c.answer a.val u) := by
  have recover (U : {U : Poly K (3 * l) // ∀ r ∈ c.kept, U.val.eval r ∈ c.lists P u r}) :
      U.val = c.answer (S.first (3 * l) U.val) u :=
    c.eq_answer ((controlled_pass c P u U.val).mp U.property).2
  have first_answer (a : X → F) : S.first (3 * l) (c.answer a u) = a :=
    congrArg Prod.fst (c.fits a u).1
  refine ⟨{
    toFun := fun U => ⟨S.first (3 * l) U.val, ?_⟩
    invFun := fun a => ⟨c.answer a.val u, ?_⟩
    left_inv := fun U => Subtype.ext (recover U).symm
    right_inv := fun a => Subtype.ext (first_answer a.val)
  }, fun _ => rfl, fun _ => rfl⟩
  · have localOK := ((controlled_pass c P u U.val).mp U.property).1
    rw [← recover U]
    exact localOK
  · apply (controlled_pass c P u (c.answer a.val u)).mpr
    rw [first_answer]
    exact ⟨a.property, c.fits a.val u⟩

end ControlData

#print axioms Andreev.Two.ControlData.controlled_local

end Andreev.Two
