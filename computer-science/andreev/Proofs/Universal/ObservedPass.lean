import ControlledPass
import PadPolynomials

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

/-- The rule may use any coordinates of the first array and the specified
bits of the second array. At the data positions the second reading is zero. -/
theorem observed_pass [DecidableEq K] (P : X → F → F → Prop)
    (Q : (X → F) → (B → Bit) → Prop)
    (locality : ∀ a w : X → F, (∀ d, w (S.site (.inl d)) = 0) →
      ((∀ x, P x (a x) (w x)) ↔ Q a (fun j => coord (w (S.site (.inr (π j).1))) (π j).2)))
    (u : c.switches → Bit) (Z : Finset K) (hd : Disjoint c.kept Z)
    {k : ℕ} (hl : 0 < l) (hk : Z.card + 3*l = k + 1) :
    ∃ e : {V : Andreev.Projection.BoundedPolynomial K k //
        ∀ r, V.val.eval r ∈ Andreev.paddedRow c.kept Z (c.lists P u) r} ≃
        {a : X → F // Q a ((fun j => coord (M a (S.site (.inr (π j).1))) (π j).2) + c.shift u)},
      (∀ a, (e.symm a).val.val = Andreev.rootProduct Z * (c.answer a.val u).val) ∧
      (∀ V x, (e V).val x = (S.readings x (squareRoot (V.val.val.eval (S.siteAddress x) /
        (Andreev.rootProduct Z).eval (S.siteAddress x)))).1) := by
  obtain ⟨p,hp,atRow⟩ := pad_below c.kept Z (c.lists P u) hd (by omega : 0 < 3*l) hk
  obtain ⟨g,first,inverse⟩ := c.controlled_local P u
  have cond (a : X → F) :
      (∀ x, P x (a x) (S.second (3*l) (c.answer a u) x)) ↔
        Q a ((fun j => coord (M a (S.site (.inr (π j).1))) (π j).2) + c.shift u) := by
    have fit := c.fits a u
    have zero : S.data (3*l) (c.answer a u) = 0 := congrArg (fun t => t.2.2) fit.1
    rw [← c.offset a u _ fit.1 fit.2]
    exact locality a _ (fun d => congrFun zero d)
  let e := p.symm.trans (g.trans (Equiv.subtypeEquivRight cond))
  refine ⟨e,?_,?_⟩
  · intro a
    change (p (g.symm ((Equiv.subtypeEquivRight cond).symm a))).val.val = _
    rw [hp, inverse]
    rfl
  · intro V x
    have site : S.siteAddress x ∈ T := (S.address (.inl x)).property
    have ev := atRow (p.symm V) _ ((c.mem_kept _).mpr (.inl site))
    rw [p.apply_symm_apply] at ev
    change (g (p.symm V)).val x = _
    rw [first,ev]
    rfl

end ControlData

#print axioms ControlData.observed_pass

end Andreev.Two
