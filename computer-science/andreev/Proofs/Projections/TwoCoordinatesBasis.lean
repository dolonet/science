import OrbitPool

namespace Andreev.Two

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

private def fromCoordinates (β : K) : F × F →ₗ[F] K where
  toFun x := algebraMap F K x.2 + β * algebraMap F K x.1
  map_add' x y := by
    change algebraMap F K (x.2 + y.2) + β * algebraMap F K (x.1 + y.1) = _
    simp only [map_add]
    ring
  map_smul' c x := by
    change algebraMap F K (c • x.2) + β * algebraMap F K (c • x.1) =
      c • (algebraMap F K x.2 + β * algebraMap F K x.1)
    rw [Algebra.smul_def c (algebraMap F K x.2 + β * algebraMap F K x.1)]
    simp only [smul_eq_mul, map_mul]
    ring

private theorem fromCoordinates_injective (q : SquareField F K) {β : K}
    (hβ : q.σ β ≠ β) : Function.Injective (fromCoordinates (F := F) β) := by
  intro x y h
  change algebraMap F K x.2 + β * algebraMap F K x.1 =
    algebraMap F K y.2 + β * algebraMap F K y.1 at h
  have conjugated := congrArg q.σ h
  simp only [map_add, map_mul, AlgEquiv.commutes] at conjugated
  have product : (q.σ β - β) * (algebraMap F K x.1 - algebraMap F K y.1) = 0 := by
    linear_combination conjugated - h
  have first : x.1 = y.1 :=
    (algebraMap F K).injective
      (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr hβ)))
  rw [first] at h
  exact Prod.ext first ((algebraMap F K).injective (add_right_cancel h))

noncomputable def SquareField.coords (q : SquareField F K) {β : K} (hβ : q.σ β ≠ β) :
    K ≃ₗ[F] F × F :=
  (LinearEquiv.ofBijective (fromCoordinates β)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fromCoordinates_injective q hβ, by rw [Fintype.card_prod, q.card, pow_two]⟩)).symm

theorem SquareField.coords_symm (q : SquareField F K) {β : K}
    (hβ : q.σ β ≠ β) (a b : F) :
    (q.coords hβ).symm (a, b) = algebraMap F K b + β * algebraMap F K a := rfl

theorem SquareField.exists_nonfixed (q : SquareField F K) : ∃ β : K, q.σ β ≠ β := by
  by_contra h
  push_neg at h
  have onto : Function.Surjective (algebraMap F K) :=
    fun x => q.fixed.mp (h x)
  have size := Fintype.card_le_of_surjective (algebraMap F K) onto
  rw [q.card, pow_two] at size
  have strict := Nat.mul_lt_mul_of_pos_left (Fintype.one_lt_card (α := F))
    (Fintype.card_pos (α := F))
  exact (not_lt_of_ge size) (by simpa only [Nat.mul_one] using strict)

#print axioms SquareField.coords
#print axioms SquareField.coords_symm
#print axioms SquareField.exists_nonfixed

end Andreev.Two
