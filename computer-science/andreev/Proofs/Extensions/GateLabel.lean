import GateData

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Projection Andreev.Bit DG285.Grid Matrix

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] {n s r k : ℕ} {q : Extension F K r} {a : Sites q (Fin s)}
  {b : OrbitBasis a} {g : Front a} {t : Tune q} {c : Circuit n s} {u : F}
  (S : Setting b g t (mat c u))

theorem label_spec (Z : Finset K) (hd : Disjoint (b.rows g) Z) (i : Fin n) :
    Function.Injective (label g b t c Z i) ∧
      ∀ y, y ∈ lists S Z (address a c i) ↔ ∃ d, y = label g b t c Z i d := by
  have hi := input_mem b g c i
  have hscale : (rootProduct Z).eval (address a c i) ≠ 0 :=
    fun h => Finset.disjoint_left.mp hd hi
      ((Andreev.eval_rootProduct_eq_zero_iff Z _).mp h)
  constructor
  · intro d e h
    exact mark_inj F c i (site_inj g b t (c.input i)
      (mul_left_cancel₀ hscale h))
  · intro y
    rw [lists, Andreev.paddedRow, if_pos hi]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨d, e, h, rfl⟩ := (S.site (rule c u) (c.input i) z).mp hz
      obtain ⟨bit, hbit⟩ := (input_rule c u i d e).mp h
      exact ⟨bit, congrArg (fun p => (rootProduct Z).eval (address a c i) *
        siteSymbol g b t (c.input i) p) hbit⟩
    · rintro ⟨bit, rfl⟩
      rcases hmark : mark F c i bit with ⟨d, e⟩
      refine ⟨siteSymbol g b t (c.input i) (d, e), ?_, ?_⟩
      · exact (S.site (rule c u) (c.input i) _).mpr
          ⟨d, e, (input_rule c u i d e).mpr ⟨bit, hmark.symm⟩, rfl⟩
      · simp only [label, hmark]

#print axioms Andreev.MatrixGate.label_spec

end Andreev.MatrixGate
