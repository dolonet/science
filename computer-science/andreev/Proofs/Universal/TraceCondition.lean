import OrbitTrace

namespace Andreev.Subfield

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

private theorem traceCondition_base (h u z : K) :
    ∃ a : F, algebraMap F K a = q.tr (h * q.σ z / u) :=
  q.fixed.mp (q.tr_fixed _)

theorem Extension.trace_condition {h u : K} (hh : q.tr h = 1) (hu : u ≠ 0) :
    ∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ z, q.tr (h * q.σ z / u) = 0 ↔ L z = 0 := by
  let L : K →ₗ[F] F :=
    { toFun := fun z => (traceCondition_base q h u z).choose
      map_add' := by
        intro x y
        apply (algebraMap F K).injective
        rw [(traceCondition_base q h u (x + y)).choose_spec]
        simp only [map_add, (traceCondition_base q h u _).choose_spec,
          mul_add, add_div, q.tr_add]
      map_smul' := by
        intro a z
        apply (algebraMap F K).injective
        rw [(traceCondition_base q h u (a • z)).choose_spec]
        simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul, q.σ.commutes,
          (traceCondition_base q h u _).choose_spec]
        rw [mul_left_comm h, mul_div_assoc, q.tr_mul (q.σ.commutes a)] }
  have eval (z : K) : algebraMap F K (L z) = q.tr (h * q.σ z / u) :=
    (traceCondition_base q h u z).choose_spec
  refine ⟨L, ?_, ?_⟩
  · intro hL
    have e := eval (q.σ.symm u)
    rw [hL, LinearMap.zero_apply, map_zero, AlgEquiv.apply_symm_apply] at e
    simp [hu, hh] at e
  · intro z
    rw [← eval]
    simpa only [map_zero] using ((algebraMap F K).injective.eq_iff :
      algebraMap F K (L z) = algebraMap F K 0 ↔ L z = 0)

#print axioms Extension.trace_condition

end Andreev.Subfield
