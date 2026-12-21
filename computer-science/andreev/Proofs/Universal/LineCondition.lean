import OrbitTrace
import TwoCoordinatesBasis

namespace Andreev.Subfield

open Andreev.Two

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

/-- In a quadratic extension, a nonzero multiple of the base field is a linear kernel. -/
theorem Extension.line_condition (hr : r = 2) {u : K} (hu : u ≠ 0) :
    ∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ z, q.σ (z/u) = z/u ↔ L z = 0 := by
  subst r
  let s : SquareField F K := ⟨q.card, q.σ, q.frob⟩
  obtain ⟨β, hβ⟩ := s.exists_nonfixed
  let e := s.coords hβ
  have base (a : F) : e.symm (0,a) = algebraMap F K a := by
    change (s.coords hβ).symm (0,a) = _
    rw [s.coords_symm]
    simp
  let L := (LinearMap.fst F F F).comp (e.toLinearMap.comp (LinearMap.mulLeft F u⁻¹))
  have applyL (z : K) : L z = (e (z/u)).1 := by
    change (e (u⁻¹ * z)).1 = _
    rw [div_eq_mul_inv, mul_comm u⁻¹ z]
  refine ⟨L, ?_, ?_⟩
  · intro h
    have hz := LinearMap.congr_fun h (e.symm (1,0) * u)
    rw [applyL, mul_div_cancel_right₀ _ hu, e.apply_symm_apply] at hz
    exact one_ne_zero hz
  · intro z
    rw [applyL, q.fixed]
    constructor
    · rintro ⟨a, ha⟩
      rw [← ha, ← base, e.apply_symm_apply]
    · intro hz
      refine ⟨(e (z/u)).2, ?_⟩
      have he : e (z/u) = (0, (e (z/u)).2) := Prod.ext hz rfl
      rw [← base, ← he, e.symm_apply_apply]

#print axioms Andreev.Subfield.Extension.line_condition

end Andreev.Subfield
