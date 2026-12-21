import TraceWitness
import RotateSum

namespace Andreev.Subfield

open Function Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

noncomputable def Extension.step (i : ℕ) : K ≃ₐ[F] K :=
  Nat.rec (motive := fun _ => K ≃ₐ[F] K) AlgEquiv.refl (fun _ a => a.trans q.σ) i

theorem Extension.step_apply (i : ℕ) (z : K) :
    q.step i z = q.σ^[i] z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ← ih]
    rfl

theorem Extension.step_fix {x : K} (h : q.σ x = x) (i : ℕ) : q.step i x = x :=
  (q.step_apply i x).trans (iterate_fixed h i)

noncomputable def Extension.tr (z : K) : K := ∑ i : Fin r, q.step i.val z

theorem Extension.tr_conj (z : K) : q.tr (q.σ z) = q.tr z := by
  simp only [Extension.tr, q.step_apply, ← iterate_succ_apply]
  exact rotate_sum (fun j => q.σ^[j] z) (q.cycle z)

theorem Extension.tr_fixed (z : K) : q.σ (q.tr z) = q.tr z := by
  simp only [Extension.tr, map_sum, q.step_apply, ← iterate_succ_apply' q.σ]
  exact rotate_sum (fun j => q.σ^[j] z) (q.cycle _)

theorem Extension.tr_add (x y : K) : q.tr (x+y) = q.tr x + q.tr y := by
  simp only [Extension.tr, map_add, sum_add_distrib]

theorem Extension.tr_sub (x y : K) : q.tr (x-y) = q.tr x - q.tr y := by
  simp only [Extension.tr, map_sub, sum_sub_distrib]

theorem Extension.tr_mul {c : K} (hc : q.σ c = c) (x : K) :
    q.tr (c*x) = c*q.tr x := by
  simp only [Extension.tr, map_mul, q.step_fix hc, mul_sum]

theorem Extension.tr_one : ∃ γ : K, q.tr γ = 1 := by
  obtain ⟨z,hz⟩ := q.trace_witness
  have hn : q.tr z ≠ 0 := by simpa only [Extension.tr, q.step_apply] using hz
  refine ⟨(q.tr z)⁻¹ * z, ?_⟩
  rw [q.tr_mul (by rw [map_inv₀, q.tr_fixed]), inv_mul_cancel hn]

#print axioms Extension.step_apply
#print axioms Extension.step_fix
#print axioms Extension.tr_conj
#print axioms Extension.tr_fixed
#print axioms Extension.tr_add
#print axioms Extension.tr_sub
#print axioms Extension.tr_mul
#print axioms Extension.tr_one

end Andreev.Subfield
