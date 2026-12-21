import OrbitMatrix
import OrbitColumnSpan
import CoordinateBasis

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber FiniteDimensional

variable {u : ℕ} {K T F : Type} [Field K] [Field F] [Algebra F K] [Fintype T]

structure WideData (y : T → K) (ℓ : K →ₗ[F] (Fin u → F))
    (U : Submodule F (T → Fin u → F)) where
  n : ℕ
  pos : 0 < n
  rank : n = finrank F U
  Q : Fin n → K[X]
  W : Fin n → K[X]
  monic : ∀ j, (Q j).Monic
  irred : ∀ j, Irreducible (Q j)
  degree : ∀ j, (Q j).natDegree = 3
  distinct : Function.Injective Q
  low : ∀ j, W j ≠ 0 ∧ (W j).natDegree < 3
  regular : ∀ j a, (Q j).eval a ≠ 0
  expand : (Fin n → F) ≃ ↥U
  formula : ∀ b, (expand b).val = ∑ j, b j •
    (fun t => ℓ ((W j).eval (y t) / (Q j).eval (y t)))

theorem packWide {Y Z : Type} [Fintype K] [Fintype Y] [Fintype Z] [Nonempty T] (y : T → K) (ℓ : K →ₗ[F] (Fin u → F))
    (hu : 0 < u) (l : OrbitRows (I := Y) y) (r : OrbitRows (I := Z) y)
    {n : ℕ} (ix : Fin n → FractionIndex l.a r.a)
    (inj : Function.Injective (fractionDen l.a r.a ∘ ix))
    (ind : LinearIndependent F (fractionColumn l.a r.a y ℓ ∘ ix))
    (span : Submodule.span F (Set.range (fractionColumn l.a r.a y ℓ ∘ ix)) =
      labels F (Fin u → F) l.i r.i)
    (dim : n = finrank F (labels F (Fin u → F) l.i r.i)) :
    ∃ B : WideData y ℓ (labels F (Fin u → F) l.i r.i),
      ∃ h : B.n = n, (∀ j, B.Q j = fractionDen l.a r.a (ix (Fin.cast h j))) ∧
        ∀ j, B.W j = fractionNumPoly l.a r.a (ix (Fin.cast h j)) := by
  let U := labels F (Fin u → F) l.i r.i
  let col := fractionColumn l.a r.a y ℓ ∘ ix
  let W := Submodule.span F (Set.range col)
  let basis : Basis (Fin n) F W := Basis.span ind
  let transfer := LinearEquiv.ofEq W U span
  have hw (j : Fin n) := fraction_spec l.a r.a y ℓ (ix j) (ind.ne_zero j)
  have pos := (label_dim F hu l.i r.i).1
  rw [← dim] at pos
  refine ⟨⟨n, pos, dim, fractionDen l.a r.a ∘ ix, fractionNumPoly l.a r.a ∘ ix,
    fun j => (hw j).1, fun j => (hw j).2.1, fun j => (hw j).2.2.1,
    inj, fun j => (hw j).2.2.2.1, ?_, basis.equivFun.symm.toEquiv.trans transfer.toEquiv,
    ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  · intro j a h
    have H := degree_eq_one_of_irreducible_of_root (hw j).2.1 h
    rw [degree_eq_natDegree (hw j).2.1.ne_zero, (hw j).2.2.1] at H
    exact (by decide : (3 : WithBot ℕ) ≠ 1) H
  · intro b
    change ((transfer (basis.equivFun.symm b) : U) : T → Fin u → F) = _
    rw [LinearEquiv.coe_ofEq_apply, basis.equivFun_symm_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul, basis, Basis.span_apply, Function.comp_apply]
    rfl

#print axioms WideData
#print axioms packWide

end Andreev.Bit
