import GreedyTrace

open scoped BigOperators
open Matrix

namespace Andreev.Two

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

theorem prescribe (basis : Basis (Fin n) F V) (L : Fin n → V →ₗ[F] F)
    (hd : Matrix.det (fun i j => L i (basis j) : Matrix (Fin n) (Fin n) F) ≠ 0)
    (offset target : V →ₗ[F] F) :
    ∃ w : Fin n → F, offset + ∑ i, w i • L i = target := by
  let R := (fun i j => L i (basis j) : Matrix (Fin n) (Fin n) F)ᵀ
  have hR : IsUnit R.det := by
    exact isUnit_iff_ne_zero.mpr (by simpa only [R, Matrix.det_transpose] using hd)
  let rhs : Fin n → F := fun j => (target - offset) (basis j)
  let w := R⁻¹ *ᵥ rhs
  have hw : R *ᵥ w = rhs := by
    change R *ᵥ (R⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec]
  refine ⟨w, basis.ext fun j => ?_⟩
  have hj := congrFun hw j
  simp only [Matrix.mulVec, dotProduct, R, Matrix.transpose_apply, rhs,
    LinearMap.sub_apply, mul_comm] at hj
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [hj, add_comm, sub_add_cancel]

end Andreev.Two

#print axioms Andreev.Two.prescribe
