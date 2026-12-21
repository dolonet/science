import TwoDirections
import TwoCoordinatesBasis

namespace Andreev.Two

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  (q : SquareField F K) {β : K} (hβ : q.σ β ≠ β)

theorem SquareField.coordinates (a b : F) :
    q.coords hβ (algebraMap F K b + β * algebraMap F K a) = (a,b) :=
  (q.coords hβ).apply_symm_apply (a,b)

noncomputable def SquareField.lineTest (d : K) : K →ₗ[F] F :=
  (LinearMap.fst F F F).comp
    ((q.coords hβ).toLinearMap.comp (LinearMap.mulLeft F d⁻¹))

theorem SquareField.lineTest_iff {d : K} (hd : d ≠ 0) (z : K) :
    q.lineTest hβ d z = 0 ↔ onLine F d z := by
  change (q.coords hβ (d⁻¹ * z)).1 = 0 ↔ _
  constructor
  · intro h
    let a := (q.coords hβ (d⁻¹ * z)).2
    have hc : q.coords hβ (d⁻¹ * z) = (0,a) := Prod.ext h rfl
    have e := (q.coords hβ).injective (hc.trans (q.coordinates hβ 0 a).symm)
    simp only [map_zero, mul_zero, add_zero] at e
    exact ⟨a,by rw [← e,mul_inv_cancel_left₀ hd]⟩
  · rintro ⟨a,rfl⟩
    rw [inv_mul_cancel_left₀ hd]
    simpa using congrArg Prod.fst (q.coordinates hβ 0 a)

theorem SquareField.lineTest_ne {d : K} (hd : d ≠ 0) :
    q.lineTest hβ d ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (d * β)
  change (q.coords hβ (d⁻¹ * (d * β))).1 = 0 at e
  rw [inv_mul_cancel_left₀ hd] at e
  have h1 : (q.coords hβ β).1 = 1 := by
    simpa using congrArg Prod.fst (q.coordinates hβ 1 0)
  exact one_ne_zero (h1.symm.trans e)

theorem SquareField.line_conj (d z : K) :
    onLine F (q.σ d) z ↔ onLine F d (q.σ z) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a, by rw [map_mul, q.invol, q.σ.commutes]⟩
  · rintro ⟨a,h⟩
    exact ⟨a, by simpa only [map_mul,q.invol,q.σ.commutes] using congrArg q.σ h⟩

private noncomputable def scalePair {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (F × F) ≃ₗ[F] (F × F) where
  toFun p := (p.1 / a,p.2 / b)
  invFun p := (p.1 * a,p.2 * b)
  left_inv p := Prod.ext (div_mul_cancel₀ _ ha) (div_mul_cancel₀ _ hb)
  right_inv p := Prod.ext (mul_div_cancel_right₀ _ ha) (mul_div_cancel_right₀ _ hb)
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [mul_div_assoc]

noncomputable def SquareField.readAt {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    K ≃ₗ[F] F × F := (q.coords hβ).trans (scalePair ha hb)

theorem SquareField.readAt_apply {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (u v : F) :
    q.readAt hβ ha hb (algebraMap F K v + β * algebraMap F K u) = (u/a,v/b) := by
  change scalePair ha hb (q.coords hβ _) = _
  rw [q.coordinates hβ]
  rfl

#print axioms SquareField.coordinates
#print axioms SquareField.lineTest_iff
#print axioms SquareField.lineTest_ne
#print axioms SquareField.line_conj
#print axioms SquareField.readAt_apply

end Andreev.Two
