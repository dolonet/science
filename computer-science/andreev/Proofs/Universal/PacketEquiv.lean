import PacketMatch
import TraceControlsField

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

open DG29.TraceControls

theorem Setting.equiv (P : V → F → F → Prop) :
    ∃ e : {Z : Poly K g.A.card // ∀ z ∈ b.rows g, Z.val.eval z ∈ s.lists P z} ≃
        {v : V → F // ∀ i, P i (v i) ((M *ᵥ v) i)},
      (∀ v, (e.symm v).val.val = s.poly v.val) ∧
      ∀ Z i, Z.val.val.eval (a.x i) = siteSymbol g b t i ((e Z).val i,(M *ᵥ (e Z).val) i) := by
  let D := {v : V → F // ∀ i, P i (v i) ((M *ᵥ v) i)}
  let W := {Z : Poly K g.A.card // ∀ z ∈ b.rows g, Z.val.eval z ∈ s.lists P z}
  let write (v : D) : W := ⟨⟨s.poly v.val, (s.poly_fits v.val).1⟩,
    (s.matches P _ (s.poly_fits v.val).1).mpr ⟨v.val,v.property,rfl⟩⟩
  have inj : Injective write := by
    intro v w h
    exact Subtype.ext (s.injective (congrArg (fun Z : W => Z.val.val) h))
  have onto : Surjective write := by
    intro Z
    obtain ⟨v,hv,eq⟩ := (s.matches P _ Z.val.property).mp Z.property
    exact ⟨⟨v,hv⟩,Subtype.ext (Subtype.ext eq.symm)⟩
  let e := Equiv.ofBijective write ⟨inj,onto⟩
  refine ⟨e.symm,fun _ => rfl,?_⟩
  intro Z i
  have eq : s.poly (e.symm Z).val = Z.val.val :=
    congrArg (fun p : W => p.val.val) (e.apply_symm_apply Z)
  exact (congrArg (Polynomial.eval (a.x i)) eq.symm).trans (s.poly_site _ _)

#print axioms Setting.equiv

end Andreev.Subfield
