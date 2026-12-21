import OrbitPool
import TransferBasis

namespace Andreev.Two

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  (q : SquareField F K)

private theorem trace_base (z : K) :
    ∃ a : F, algebraMap F K a = z + q.σ z :=
  q.fixed.mp (by rw [map_add,q.invol,add_comm])

noncomputable def SquareField.tr : K →ₗ[F] F where
  toFun z := (trace_base q z).choose
  map_add' x y := by
    apply (algebraMap F K).injective
    rw [(trace_base q (x+y)).choose_spec]
    simp only [map_add,(trace_base q _).choose_spec]
    ring
  map_smul' a z := by
    apply (algebraMap F K).injective
    rw [(trace_base q (a • z)).choose_spec]
    simp only [RingHom.id_apply, smul_eq_mul, map_mul, (trace_base q _).choose_spec,
      Algebra.smul_def,q.σ.commutes]
    ring

theorem SquareField.tr_eq (z : K) : algebraMap F K (q.tr z) = z + q.σ z :=
  (trace_base q z).choose_spec

theorem SquareField.good_shift {β : K} (h : q.σ β ≠ β) :
    ∃ α, (α = β ∨ α = 1+β) ∧ α ≠ 0 ∧ q.σ α ≠ α ∧ α + q.σ α ≠ 0 := by
  by_cases hn : β + q.σ β = 0
  · have ne : q.σ (1+β) ≠ 1+β := by simpa using h
    refine ⟨1+β,Or.inr rfl,fun e => ne (by rw [e,map_zero]),ne,?_⟩
    intro eq
    rw [map_add,map_one] at eq
    apply h
    linear_combination (1+β)*hn - β*eq
  · exact ⟨β,Or.inl rfl,fun e => h (by rw [e,map_zero]),h,hn⟩

theorem SquareField.ratio {α : K} (moved : q.σ α ≠ α) (nonzero : α + q.σ α ≠ 0) :
    α / q.σ α ≠ q.σ (α / q.σ α) := by
  have ha : α ≠ 0 := fun h => moved (by rw [h,map_zero])
  have hb : q.σ α ≠ 0 := (map_ne_zero q.σ).mpr ha
  rw [map_div₀,q.invol,Ne,div_eq_div_iff hb ha]
  intro eq
  apply mul_ne_zero (sub_ne_zero.mpr moved) nonzero
  linear_combination -eq

#print axioms SquareField.tr_eq
#print axioms SquareField.good_shift
#print axioms SquareField.ratio

end Andreev.Two
