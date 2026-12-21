import OrbitWord

namespace Andreev.Word

open Andreev.CubicFiber

noncomputable section

variable {K : Type} [Field K] {a c u : K}

open scoped Classical

private theorem turn_none (a : K) : turn a none = some 0 := rfl

private theorem turn_zero (ha : a ≠ 0) : turn a (some 0) = some a := by
  simp [turn, Ne.symm ha, tau, pow_two, ha]

private theorem turn_self (a : K) : turn a (some a) = none := by
  simp [turn]

theorem turn_three (ha : a ≠ 0) (z : Option K) :
    turn a (turn a (turn a z)) = z := by
  cases z with
  | none => simp only [turn_none, turn_zero ha, turn_self]
  | some x =>
    by_cases hx₀ : x = 0
    · subst x
      simp only [turn_none, turn_zero ha, turn_self]
    by_cases hx : x = a
    · subst x
      simp only [turn_none, turn_zero ha, turn_self]
    have h₁ := tau_ne_a ha hx₀ hx
    have h₂ := tau_ne_a ha (tau_ne_zero ha hx) h₁
    simp only [turn, if_neg hx, if_neg h₁, if_neg h₂, tau_tau_tau ha hx₀ hx]

private theorem turn_bijective (ha : a ≠ 0) : Function.Bijective (turn a) := by
  have hLeft : Function.LeftInverse (turn a ∘ turn a) (turn a) := turn_three ha
  have hRight : Function.RightInverse (turn a ∘ turn a) (turn a) := turn_three ha
  exact ⟨hLeft.injective, hRight.surjective⟩

theorem walk_bijective (hc : c ≠ 0) (w : List Bool) :
    Function.Bijective (walk c w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons b w ih =>
    have h : (if b then c else 1) ≠ 0 := by
      cases b <;> simp [hc]
    exact (turn_bijective h).comp ih

theorem walk_append (c : K) (w v : List Bool) (x : Option K) :
    walk c (w ++ v) x = walk c w (walk c v x) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (step c b) ih

private theorem move_ne_zero (ha : a ≠ 0) {v : K × K} (hv : v ≠ 0) :
    move a v ≠ 0 := by
  rcases v with ⟨p, q⟩
  intro hm
  have hq : q = 0 :=
    (mul_eq_zero.mp (congrArg Prod.fst hm)).resolve_left (pow_ne_zero 2 ha)
  have hp : p = 0 := by simpa [move, hq] using congrArg Prod.snd hm
  exact hv (Prod.ext hp hq)

theorem point_move (ha : a ≠ 0) {v : K × K} (hv : v ≠ 0) :
    point (move a v) = turn a (point v) := by
  rcases v with ⟨p, q⟩
  by_cases hq : q = 0
  · have hd : a * q - p ≠ 0 := by
      intro hd
      exact move_ne_zero ha hv (Prod.ext (by simp [move, hq]) hd)
    have hp : p ≠ 0 := by simpa [hq] using hd
    simp [point, move, turn, hq, hp]
  by_cases hx : p / q = a
  · have hd : a * q - p = 0 := sub_eq_zero.mpr ((div_eq_iff hq).mp hx).symm
    simp [point, move, turn, hq, hx, hd]
  have hd : a * q - p ≠ 0 := by
    intro hd
    exact hx ((div_eq_iff hq).mpr (sub_eq_zero.mp hd).symm)
  simp only [point, move, Prod.fst, Prod.snd, if_neg hq, turn, if_neg hx, if_neg hd,
    Option.some.injEq, tau]
  rw [show a - p / q = (a * q - p) / q by field_simp [hq], div_div_eq_mul_div]

private theorem point_scale {s : K} (hs : s ≠ 0) (v : K × K) :
    point (s * v.1, s * v.2) = point v := by
  by_cases hv : v.2 = 0
  · simp [point, hv]
  simp [point, hs, hv, mul_div_mul_left _ _ hs]

theorem walk_rise (hu : u ≠ 0) {v : K × K} (hv : v ≠ 0) :
    walk u⁻¹ [false, true, true] (point v) = point (rise u v) := by
  have hi : u⁻¹ ≠ 0 := inv_ne_zero hu
  have hv₁ := move_ne_zero hi hv
  have hv₂ := move_ne_zero hi hv₁
  change turn 1 (turn u⁻¹ (turn u⁻¹ (point v))) = _
  rw [← point_move hi hv, ← point_move hi hv₁, ← point_move one_ne_zero hv₂]
  -- The three moves give the same projective point as the normalized rise.
  have hs : move 1 (move u⁻¹ (move u⁻¹ v)) =
      (-(u⁻¹) ^ 3 * (rise u v).1, -(u⁻¹) ^ 3 * (rise u v).2) := by
    apply Prod.ext <;> simp only [move, rise, one_pow, one_mul] <;> field_simp [hu] <;> ring
  rw [hs, point_scale (neg_ne_zero.mpr (pow_ne_zero 3 hi))]

private theorem rise_ne_zero (hu : u ≠ 0) {v : K × K} (hv : v ≠ 0) :
    rise u v ≠ 0 := by
  rcases v with ⟨p, q⟩
  intro hr
  have hp : p = 0 :=
    (mul_eq_zero.mp (congrArg Prod.fst hr)).resolve_left (pow_ne_zero 2 hu)
  have hq : q = 0 := by simpa [rise, hp] using congrArg Prod.snd hr
  exact hv (Prod.ext hp hq)

private theorem bits_ne_zero (hu : u ≠ 0) (w : List Bool) : bits u w ≠ 0 := by
  induction w with
  | nil =>
    intro h
    exact one_ne_zero (congrArg Prod.snd h)
  | cons b w ih =>
    cases b
    · exact rise_ne_zero hu ih
    · exact move_ne_zero one_ne_zero (rise_ne_zero hu ih)

theorem walk_encode (hu : u ≠ 0) (w : List Bool) :
    walk u⁻¹ (encode w) (some 0) = point (bits u w) := by
  induction w with
  | nil => simp [encode, walk, point, bits]
  | cons b w ih =>
    have hw := bits_ne_zero hu w
    rw [encode, walk_append, walk_append, ih, walk_rise hu hw]
    cases b
    · rfl
    · exact (point_move one_ne_zero (rise_ne_zero hu hw)).symm

#print axioms turn_three
#print axioms walk_bijective
#print axioms walk_append
#print axioms point_move
#print axioms walk_rise
#print axioms walk_encode

end

end Andreev.Word
