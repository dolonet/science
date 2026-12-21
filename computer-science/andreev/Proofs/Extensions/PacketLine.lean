import PacketLists

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.forms (hr : r = 2) :
    (∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ z, q.σ z = z ↔ L z = 0) ∧
    (∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ z, t.line z ↔ L z = 0) ∧
    ∀ j, ∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ z, t.test (s.l j) z ↔ L z = 0 := by
  refine ⟨?_, q.line_condition hr t.unit, fun j => ?_⟩
  · simpa only [div_one] using q.line_condition hr (one_ne_zero : (1 : K) ≠ 0)
  · exact q.trace_condition (t.normal (s.fixed j)) t.unit

theorem same_plane (g : Front a) (b : OrbitBasis a) (t : Tune q) :
    ∃ W : Submodule F K, FiniteDimensional.finrank F W = 2 ∧
      ∀ i, LinearMap.range (siteSymbol g b t i) = W := by
  refine ⟨LinearMap.range (planeMap F t.β 1 1), ?_, fun i => ?_⟩
  · rw [LinearMap.finrank_range_of_inj
      (q.plane_injective t.moved one_ne_zero one_ne_zero (map_one _) (map_one _)),
      FiniteDimensional.finrank_prod, FiniteDimensional.finrank_self]
  · exact q.plane_range (nodalSlope_ne_zero _ _) (nodalValue_ne_zero (b.base_out i))
      (g.scale_fixed i) (b.scale_fixed i)

#print axioms Andreev.Subfield.Setting.forms
#print axioms Andreev.Subfield.same_plane

end Andreev.Subfield
