import GateData

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Projection Andreev.Bit DG285.Grid Matrix

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] {n s r k : ℕ} {q : Extension F K r} {a : Sites q (Fin s)}
  {b : OrbitBasis a} {g : Front a} {t : Tune q} {c : Circuit n s} {u : F}
  (S : Setting b g t (mat c u))

/-- Padding preserves the bijection with accepted inputs and scales each input label. -/
theorem padded (hu : Good u) (Z : Finset K) (hd : Disjoint (b.rows g) Z)
    (hk : Z.card + g.A.card = k + 1) :
    ∃ e : {V : BoundedPolynomial K k // ∀ z, V.val.eval z ∈ lists S Z z} ≃
        {x // accepted c x},
      (∀ x, (e.symm x).val.val = rootProduct Z * S.poly (vector F (eval c x.val))) ∧
      ∀ V i, V.val.val.eval (address a c i) = label g b t c Z i ((e V).val i) := by
  obtain ⟨pad, hpad, _⟩ :=
    Andreev.Two.pad_below (b.rows g) Z (S.lists (rule c u)) hd (positive g) hk
  obtain ⟨read, hread, _⟩ := S.equiv (rule c u)
  let e : {V : BoundedPolynomial K k // ∀ z, V.val.eval z ∈ lists S Z z} ≃
      {x // accepted c x} := pad.symm.trans (read.trans (solution c u hu).symm)
  have he (x : {x // accepted c x}) :
      (e.symm x).val.val = rootProduct Z * S.poly (vector F (eval c x.val)) := by
    change (pad (read.symm (solution c u hu x))).val.val = _
    rw [hpad, hread]
    rfl
  refine ⟨e, he, ?_⟩
  intro V i
  have hp := he (e V)
  rw [e.symm_apply_apply V] at hp
  rw [hp, Polynomial.eval_mul, label]
  change _ * (S.poly _).eval (a.x (c.input i)) = _
  rw [S.poly_site, input_zero, mark_right c i (e V).val (e V).property]
  simp [vector, input_value]

#print axioms Andreev.MatrixGate.padded

end Andreev.MatrixGate
