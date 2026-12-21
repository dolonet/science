import ChartChange

namespace Andreev.Two

variable {F : Type} [Field F]

private noncomputable def matrixPoint (u v : F) : Option F := by
  classical
  exact if v = 0 then none else some (u / v)

/-- The projective action of a matrix, in the affine chart with infinity represented by none. -/
noncomputable def matrixAct (a b c e : F) : Option F → Option F
  | none => matrixPoint a c
  | some x => matrixPoint (a * x + b) (c * x + e)

theorem matrixAct_none (a b c e : F) :
    matrixAct a b c e none = (by classical exact if c = 0 then none else some (a / c)) :=
  rfl

theorem matrixAct_some (a b c e x : F) :
    matrixAct a b c e (some x) =
      (by classical exact if c * x + e = 0 then none else some ((a * x + b) / (c * x + e))) :=
  rfl

private theorem matrixAct_point (a b c e u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    matrixAct a b c e (matrixPoint u v) =
      matrixPoint (a * u + b * v) (c * u + e * v) := by
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := h.resolve_right (by simp)
    by_cases hc : c = 0
    · simp [matrixAct, matrixPoint, hc]
    · simp [matrixAct, matrixPoint, hc, mul_ne_zero hc hu, mul_div_mul_right _ _ hu]
  · have hn : (a * (u / v) + b) * v = a * u + b * v := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hv]
    have hd : (c * (u / v) + e) * v = c * u + e * v := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hv]
    simp only [matrixPoint, if_neg hv, matrixAct]
    rw [← hn, ← hd]
    by_cases hd' : c * (u / v) + e = 0
    · simp [matrixPoint, hd']
    · simp [matrixPoint, hd', mul_ne_zero hd' hv, mul_div_mul_right _ _ hv]

private theorem matrixAct_coords (a b c e u v : F) (hd : a * e - b * c ≠ 0)
    (h : u ≠ 0 ∨ v ≠ 0) : a * u + b * v ≠ 0 ∨ c * u + e * v ≠ 0 := by
  by_contra! hz
  obtain ⟨hu, hv⟩ := hz
  have du : (a * e - b * c) * u = 0 := by
    linear_combination e * hu - b * hv
  have dv : (a * e - b * c) * v = 0 := by
    linear_combination a * hv - c * hu
  exact h.elim (fun h => mul_ne_zero hd h du) (fun h => mul_ne_zero hd h dv)

private theorem matrixAct_square (a b c e : F) (hd : a * e - b * c ≠ 0) (x : Option F) :
    matrixAct a b c e (matrixAct a b c e x) =
      matrixAct (a * a + b * c) (a * b + b * e) (c * a + e * c) (c * b + e * e) x := by
  cases x with
  | none =>
    change matrixAct a b c e (matrixPoint a c) = _
    have h := matrixAct_coords a b c e 1 0 hd (Or.inl one_ne_zero)
    simp only [mul_one, mul_zero, add_zero] at h
    rw [matrixAct_point _ _ _ _ _ _ h]
    rfl
  | some x =>
    change matrixAct a b c e (matrixPoint (a * x + b) (c * x + e)) =
      matrixPoint ((a * a + b * c) * x + (a * b + b * e))
        ((c * a + e * c) * x + (c * b + e * e))
    have h := matrixAct_coords a b c e x 1 hd (Or.inr one_ne_zero)
    simp only [mul_one] at h
    rw [matrixAct_point _ _ _ _ _ _ h]
    congr 1 <;> ring

private theorem matrixAct_scalar (a b c e : F)
    (h : ∀ x, matrixAct a b c e x = x) : b = 0 ∧ c = 0 ∧ a = e := by
  have hc : c = 0 := by
    by_contra hc
    simpa [matrixAct_none, hc] using h none
  have h0 := h (some 0)
  rw [matrixAct_some] at h0
  have he : e ≠ 0 := by
    intro he
    simp [he] at h0
  have hb : b = 0 := by
    simp [he] at h0
    exact h0
  have h1 := h (some 1)
  rw [matrixAct_some] at h1
  simp [hc, hb, he] at h1
  exact ⟨hb, hc, (div_eq_iff he).mp h1 |>.trans (one_mul _)⟩

private theorem scalar_matrixAct (a : F) (ha : a ≠ 0) : matrixAct a 0 0 a = id := by
  funext x
  cases x with
  | none => simp [matrixAct_none]
  | some x => simp [matrixAct_some, ha, mul_comm a x, mul_div_cancel_right₀]

/-- Every nonsingular matrix inducing a nonidentity projective involution has trace zero,
and its action is represented by a reflection. -/
theorem matrixAct_reflection (a b c e : F) (hd : a * e - b * c ≠ 0)
    (hi : Function.Involutive (matrixAct a b c e)) (hn : matrixAct a b c e ≠ id) :
    e = -a ∧ ∃ r : Reflection F, matrixAct a b c e = r.act := by
  have hs : ∀ x, matrixAct (a * a + b * c) (a * b + b * e)
      (c * a + e * c) (c * b + e * e) x = x := fun x => (matrixAct_square a b c e hd x).symm.trans (hi x)
  obtain ⟨hb, hc, ha⟩ := matrixAct_scalar _ _ _ _ hs
  have ht : a + e = 0 := by
    by_contra ht
    have hb' : b * (a + e) = 0 := by linear_combination hb
    have hc' : c * (a + e) = 0 := by linear_combination hc
    have ha' : (a - e) * (a + e) = 0 := by linear_combination ha
    have hb0 := (mul_eq_zero.mp hb').resolve_right ht
    have hc0 := (mul_eq_zero.mp hc').resolve_right ht
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp ha').resolve_right ht)
    subst b c e
    exact hn (scalar_matrixAct a (fun haz => hd (by simp [haz])))
  have heq : e = -a := by linear_combination ht
  subst e
  have hdet : a ^ 2 + b * c ≠ 0 := by
    intro h
    apply hd
    linear_combination -h
  have hp : b ≠ 0 ∨ c ≠ 0 ∨ a ≠ -a := by
    by_contra! h
    obtain ⟨hb, hc, hsign⟩ := h
    subst b c
    have hne : a ≠ 0 := fun hz => hd (by simp [hz])
    apply hn
    rw [← hsign]
    exact scalar_matrixAct a hne
  let r : Reflection F := ⟨a, b, c, hdet, hp⟩
  refine ⟨rfl, r, ?_⟩
  classical
  funext x
  cases x with
  | none =>
    change matrixPoint a c = matrixPoint (a * 1 + b * 0) (c * 1 - a * 0)
    simp
  | some x =>
    change matrixPoint (a * x + b) (c * x + -a) =
      matrixPoint (a * x + b * 1) (c * x - a * 1)
    simp [sub_eq_add_neg]

#print axioms matrixAct
#print axioms matrixAct_none
#print axioms matrixAct_some
#print axioms matrixAct_reflection

end Andreev.Two
