import OrbitSpan

namespace Andreev.Subfield

open Matrix

variable {K J : Type} [Field K] [Fintype J]

theorem column_det [DecidableEq J] (M : Matrix J J K) :
    M.det ≠ 0 ↔ LinearIndependent K (fun j i => M i j) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  rfl

theorem scale_columns {a : J → J → K} (ha : LinearIndependent K a)
    (c : J → K) (hc : ∀ j, c j ≠ 0) :
    LinearIndependent K (fun j i => c j * a j i) :=
  ha.units_smul (fun j => Units.mk0 _ (hc j))

theorem remove_scaling {a : J → J → K} {c : K} (hc : c ≠ 0)
    (ha : LinearIndependent K (fun j i => c * a j i)) : LinearIndependent K a := by
  have h := scale_columns ha (fun _ => c⁻¹) (fun _ => inv_ne_zero hc)
  simpa only [inv_mul_cancel_left₀ hc] using h

#print axioms column_det
#print axioms scale_columns
#print axioms remove_scaling

end Andreev.Subfield
