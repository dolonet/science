import ResponseZero
import ResponseValue
import DetColumns
import DetAvoid

namespace Andreev.Subfield

open Matrix Polynomial

variable {F K J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype J] {r : ℕ} (q : Extension F K r)

theorem Extension.response_rank (c : J → J → Fin r → K) (z : J → J → K)
    (room : 2 * (Fintype.card F ^ (r-1) - 1) * Fintype.card J < Fintype.card K - 1)
    (start : LinearIndependent K (fun j i => c j i q.last * z j i)) :
    ∃ u : K, u ≠ 0 ∧ LinearIndependent K (fun j i => q.response (c j i) (z j i) u) := by
  classical
  let M : Matrix J J K[X] := Matrix.of fun i j => q.responsePoly (c j i) (z j i)
  have hz : (M.map (eval 0)).det ≠ 0 := by
    rw [column_det]
    simpa only [M, Matrix.map_apply, Matrix.of_apply, q.response_zero] using start
  obtain ⟨v,hv,hd⟩ := det_avoid M (fun i j => q.response_degree (c j i) (z j i)) room hz
  have inv := inv_ne_zero hv
  refine ⟨v⁻¹, inv, remove_scaling (pow_ne_zero (Fintype.card F ^ (r-1) - 1) hv) ?_⟩
  have he (j i : J) : (M.map (eval v)) i j =
      v ^ (Fintype.card F ^ (r-1) - 1) * q.response (c j i) (z j i) (v⁻¹) := by
    simpa only [M, Matrix.map_apply, Matrix.of_apply, inv_inv] using
      q.response_value (c j i) (z j i) inv
  simpa only [he] using (column_det _).mp hd

#print axioms Extension.response_rank

end Andreev.Subfield
