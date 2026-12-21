import OrbitPool

namespace Andreev.Two

def onLine (F : Type) [Field F] {K : Type} [Field K] [Algebra F K] (d z : K) : Prop :=
  ∃ a : F, z = d * algebraMap F K a

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem SquareField.shift_ne_zero (q : SquareField F K) {β : K}
    (hβ : q.σ β ≠ β) (w : F) : q.σ β + algebraMap F K w ≠ 0 := by
  intro h
  have he : q.σ β = -(algebraMap F K w) := eq_neg_iff_add_eq_zero.mpr h
  apply hβ
  calc
    q.σ β = -(algebraMap F K w) := he
    _ = q.σ (q.σ β) := by rw [he, map_neg, q.σ.commutes]
    _ = β := q.invol β

private theorem onLine_sub {d x y : K} (hx : onLine F d x) (hy : onLine F d y) :
    onLine F d (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by rw [map_sub, mul_sub]⟩

private theorem SquareField.onLine_trace (q : SquareField F K) (d x : K) :
    onLine F d (d * (x + q.σ x)) := by
  have h : q.σ (x + q.σ x) = x + q.σ x := by rw [map_add, q.invol, add_comm]
  obtain ⟨a, ha⟩ := q.fixed.mp h
  exact ⟨a, by rw [ha]⟩

private theorem SquareField.line_intersection_eq_zero (q : SquareField F K) {β d z : K}
    (hβ : q.σ β ≠ β) (hd : d ≠ 0) (w : F)
    (h₁ : onLine F d z) (h₂ : onLine F (d * (q.σ β + algebraMap F K w)) z) :
    z = 0 := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hab : algebraMap F K a = (q.σ β + algebraMap F K w) * algebraMap F K b := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← hb, ← ha]
  have hc := congrArg q.σ hab
  rw [q.σ.commutes, map_mul, map_add, q.invol, q.σ.commutes, q.σ.commutes] at hc
  have hb₀ : algebraMap F K b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hβ)
    calc
      (q.σ β - β) * algebraMap F K b
          = (q.σ β + algebraMap F K w) * algebraMap F K b -
              (β + algebraMap F K w) * algebraMap F K b := by ring
      _ = 0 := by rw [← hab, ← hc, sub_self]
  rw [hb, hb₀, mul_zero]

theorem SquareField.pair_iff (q : SquareField F K) {β d : K}
    (hβ : q.σ β ≠ β) (hd : d ≠ 0) (w : F) (f g : K) :
    onLine F d (g + β * f) ∧
        onLine F (d * (q.σ β + algebraMap F K w)) (g + q.σ β * f) ↔
      g = algebraMap F K w * f + (q.σ β + algebraMap F K w) * (d / q.σ d) * q.σ f := by
  -- Both line memberships for the proposed value follow from fixed traces.
  let s := q.σ β + algebraMap F K w
  let g₀ := algebraMap F K w * f + s * (d / q.σ d) * q.σ f
  have hσd : q.σ d ≠ 0 := fun h => hd (q.σ.injective (h.trans (map_zero q.σ).symm))
  have first : onLine F d (g₀ + β * f) := by
    convert q.onLine_trace d ((β + algebraMap F K w) * f / d) using 1
    dsimp [g₀, s]
    simp only [map_div₀, map_mul, map_add, AlgEquiv.commutes]
    field_simp [hd, hσd]
    ring
  have second : onLine F (d * s) (g₀ + q.σ β * f) := by
    convert q.onLine_trace (d * s) (f / d) using 1
    dsimp [g₀, s]
    simp only [map_div₀]
    field_simp [hd, hσd]
    ring
  change _ ↔ g = g₀
  constructor
  · rintro ⟨h₁, h₂⟩
    -- The difference of two candidates lies in the intersection of the lines.
    have hz₁ : onLine F d (g - g₀) := by
      simpa only [add_sub_add_right_eq_sub] using onLine_sub h₁ first
    have hz₂ : onLine F (d * s) (g - g₀) := by
      simpa only [add_sub_add_right_eq_sub] using onLine_sub h₂ second
    exact sub_eq_zero.mp (q.line_intersection_eq_zero hβ hd w hz₁ hz₂)
  · rintro rfl
    exact ⟨first, second⟩

#print axioms onLine
#print axioms SquareField.shift_ne_zero
#print axioms SquareField.pair_iff

end Andreev.Two
