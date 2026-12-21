import OrbitTrace

namespace Andreev.Subfield

noncomputable def planeMap (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (β d e : K) : F × F →ₗ[F] K where
  toFun x := e * algebraMap F K x.2 + β * (d * algebraMap F K x.1)
  map_add' x y := by
    change e * algebraMap F K (x.2 + y.2) + β * (d * algebraMap F K (x.1 + y.1)) = _
    simp only [map_add]
    ring
  map_smul' c x := by
    change e * algebraMap F K (c • x.2) + β * (d * algebraMap F K (c • x.1)) =
      c • (e * algebraMap F K x.2 + β * (d * algebraMap F K x.1))
    rw [Algebra.smul_def c (e * algebraMap F K x.2 + β * (d * algebraMap F K x.1))]
    simp only [smul_eq_mul, map_mul]
    ring

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem planeMap_apply (β d e : K) (a c : F) :
    planeMap F β d e (a, c) = e * algebraMap F K c + β * (d * algebraMap F K a) := rfl

variable [Fintype F] [Fintype K] {r : ℕ} (q : Extension F K r)

theorem Extension.plane_injective {β d e : K} (hb : q.σ β ≠ β) (hd : d ≠ 0) (he : e ≠ 0)
    (fd : q.σ d = d) (fe : q.σ e = e) : Function.Injective (planeMap F β d e) := by
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  simp only [planeMap_apply] at h
  have conjugated := congrArg q.σ h
  simp only [map_add, map_mul, AlgEquiv.commutes, fd, fe] at conjugated
  have product : ((q.σ β - β) * d) * (algebraMap F K a - algebraMap F K a') = 0 := by
    linear_combination conjugated - h
  have first : a = a' := (algebraMap F K).injective (sub_eq_zero.mp
    ((mul_eq_zero.mp product).resolve_left (mul_ne_zero (sub_ne_zero.mpr hb) hd)))
  rw [first] at h
  exact Prod.ext first ((algebraMap F K).injective (mul_left_cancel₀ he (add_right_cancel h)))

theorem Extension.plane_range {β d e : K} (hd : d ≠ 0) (he : e ≠ 0)
    (fd : q.σ d = d) (fe : q.σ e = e) :
    LinearMap.range (planeMap F β d e) = LinearMap.range (planeMap F β 1 1) := by
  obtain ⟨d₀, hd₀⟩ := q.fixed.mp fd
  obtain ⟨e₀, he₀⟩ := q.fixed.mp fe
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a, c⟩, rfl⟩
    exact ⟨(d₀ * a, e₀ * c), by simp only [planeMap_apply, one_mul, map_mul, hd₀, he₀]⟩
  · rintro ⟨⟨a, c⟩, rfl⟩
    refine ⟨(d₀⁻¹ * a, e₀⁻¹ * c), ?_⟩
    simp only [planeMap_apply, one_mul, map_mul, map_inv₀, hd₀, he₀, ← mul_assoc,
      mul_inv_cancel hd, mul_inv_cancel he]

#print axioms Andreev.Subfield.planeMap_apply
#print axioms Andreev.Subfield.Extension.plane_injective
#print axioms Andreev.Subfield.Extension.plane_range

end Andreev.Subfield
