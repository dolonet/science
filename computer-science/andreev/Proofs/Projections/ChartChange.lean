import Reflection

namespace Andreev.Two

variable {F : Type} [Field F]

/-- Recover a projective point from its homogeneous coordinates.
The value none is infinity and some x is the affine point x. -/
private noncomputable def project (u v : F) : Option F := by
  classical
  exact if v = 0 then none else some (u / v)

private theorem project_mul (u v k : F) (hk : k ≠ 0) :
    project (u * k) (v * k) = project u v := by
  by_cases hv : v = 0
  · simp [project, hv]
  · simp [project, hv, mul_ne_zero hv hk, mul_div_mul_right _ _ hk]

private theorem project_induction {P : Option F → Prop}
    (h : ∀ u v : F, u ≠ 0 ∨ v ≠ 0 → P (project u v)) (x : Option F) : P x := by
  cases x with
  | none => simpa [project] using h 1 0 (Or.inl one_ne_zero)
  | some x => simpa [project] using h x 1 (Or.inr one_ne_zero)

/-- Evaluate a homogeneous formula on the standard representatives
(1, 0) and (x, 1). -/
private def liftProject (φ : F → F → Option F) : Option F → Option F
  | none => φ 1 0
  | some x => φ x 1

private theorem liftProject_project (φ : F → F → Option F)
    (scale : ∀ u v k, k ≠ 0 → φ (u * k) (v * k) = φ u v)
    (u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    liftProject φ (project u v) = φ u v := by
  by_cases hv : v = 0
  · subst v
    simpa [project, liftProject] using (scale 1 0 u (h.resolve_right (by simp))).symm
  · simp only [project, if_neg hv, liftProject]
    simpa [div_mul_cancel₀ _ hv] using (scale (u / v) 1 v hv).symm

/-- The projective action of a trace-zero reflection. -/
noncomputable def Reflection.act (r : Reflection F) : Option F → Option F :=
  liftProject fun u v => project (r.a * u + r.b * v) (r.c * u - r.a * v)

theorem Reflection.act_some_iff (r : Reflection F) (x y : F) :
    r.act (some x) = some y ↔ r.hits x y := by
  change project (r.a * x + r.b * 1) (r.c * x - r.a * 1) = some y ↔ r.hits x y
  simp only [mul_one]
  by_cases h : r.c * x - r.a = 0
  · have noHit : ¬ r.hits x y := fun hit => r.nonpole hit h
    simp [project, h, noHit]
  · simp only [project, if_neg h, Option.some.injEq, Reflection.hits]
    rw [div_eq_iff h, mul_comm y]

private theorem Reflection.act_project (r : Reflection F) (u v : F)
    (h : u ≠ 0 ∨ v ≠ 0) :
    r.act (project u v) = project (r.a * u + r.b * v) (r.c * u - r.a * v) := by
  refine liftProject_project _ (fun u v k hk => ?_) u v h
  simpa only [add_mul, sub_mul, mul_assoc] using
    project_mul (r.a * u + r.b * v) (r.c * u - r.a * v) k hk

private theorem Reflection.act_coords_ne_zero (r : Reflection F) (u v : F)
    (h : u ≠ 0 ∨ v ≠ 0) : r.a * u + r.b * v ≠ 0 ∨ r.c * u - r.a * v ≠ 0 := by
  by_contra! h'
  rcases h' with ⟨hu, hv⟩
  have zero_u : u * (r.a ^ 2 + r.b * r.c) = 0 := by
    linear_combination r.a * hu + r.b * hv
  have zero_v : v * (r.a ^ 2 + r.b * r.c) = 0 := by
    linear_combination r.c * hu - r.a * hv
  rcases h with h | h
  · exact (mul_ne_zero h r.det) zero_u
  · exact (mul_ne_zero h r.det) zero_v

theorem Reflection.involutive (r : Reflection F) : Function.Involutive r.act := by
  intro x
  induction x using project_induction with
  | h u v h =>
    rw [r.act_project u v h, r.act_project _ _ (r.act_coords_ne_zero u v h)]
    convert project_mul u v (r.a ^ 2 + r.b * r.c) r.det using 1
    all_goals ring_nf

private noncomputable def chartForward (o : F) : Option F → Option F :=
  liftProject fun u v => project v (u - o * v)

private noncomputable def chartBackward (o : F) : Option F → Option F :=
  liftProject fun u v => project (v + o * u) u

private theorem chartForward_project (o u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    chartForward o (project u v) = project v (u - o * v) := by
  refine liftProject_project _ (fun u v k hk => ?_) u v h
  simpa only [sub_mul, mul_assoc] using project_mul v (u - o * v) k hk

private theorem chartBackward_project (o u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    chartBackward o (project u v) = project (v + o * u) u := by
  refine liftProject_project _ (fun u v k hk => ?_) u v h
  simpa only [add_mul, mul_assoc] using project_mul (v + o * u) u k hk

private theorem chartForward_coords_ne_zero (o u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    v ≠ 0 ∨ u - o * v ≠ 0 := by
  by_cases hv : v = 0
  · exact Or.inr (by simpa [hv] using h.resolve_right (not_not_intro hv))
  · exact Or.inl hv

private theorem chartBackward_coords_ne_zero (o u v : F) (h : u ≠ 0 ∨ v ≠ 0) :
    v + o * u ≠ 0 ∨ u ≠ 0 := by
  by_cases hu : u = 0
  · exact Or.inl (by simpa [hu] using h.resolve_left (not_not_intro hu))
  · exact Or.inr hu

/-- Move a chosen point to infinity. A finite origin o gives the affine
coordinate 1 / (x - o), and choosing infinity leaves the chart unchanged. -/
noncomputable def chart (o : Option F) : Option F ≃ Option F :=
  match o with
  | none => Equiv.refl _
  | some o =>
      { toFun := chartForward o
        invFun := chartBackward o
        left_inv := by
          intro x
          induction x using project_induction with
          | h u v h =>
            rw [chartForward_project o u v h,
              chartBackward_project o _ _ (chartForward_coords_ne_zero o u v h),
              sub_add_cancel]
        right_inv := by
          intro x
          induction x using project_induction with
          | h u v h =>
            rw [chartBackward_project o u v h,
              chartForward_project o _ _ (chartBackward_coords_ne_zero o u v h),
              add_sub_cancel_right] }

theorem chart_pole (o : Option F) : chart o o = none := by
  cases o with
  | none => rfl
  | some o => simp [chart, chartForward, liftProject, project]

/-- Conjugate a reflection by the change of chart. -/
noncomputable def Reflection.change (r : Reflection F) (o : Option F) : Reflection F :=
  match o with
  | none => r
  | some o =>
      { a := r.c * o - r.a
        b := r.c
        c := r.b + 2 * r.a * o - r.c * o ^ 2
        det := by
          convert r.det using 1
          ring
        proper := by
          by_contra! h
          rcases h with ⟨hc, hb, ha⟩
          have ha' : r.a = -r.a := by simpa [hc] using ha.symm
          have ht : 2 * r.a = 0 := by linear_combination ha'
          have hb' : r.b = 0 := by simpa [hc, ht] using hb
          exact r.proper.elim (fun h => h hb') (fun h => h.elim (fun h => h hc) (fun h => h ha')) }

theorem Reflection.change_act (r : Reflection F) (o x : Option F) :
    (r.change o).act (chart o x) = chart o (r.act x) := by
  cases o with
  | none => rfl
  | some o =>
    change (r.change (some o)).act (chartForward o x) = chartForward o (r.act x)
    induction x using project_induction with
    | h u v h =>
      rw [chartForward_project o u v h,
        (r.change (some o)).act_project _ _ (chartForward_coords_ne_zero o u v h),
        r.act_project u v h,
        chartForward_project o _ _ (r.act_coords_ne_zero u v h)]
      simp only [Reflection.change]
      congr 1 <;> ring

#print axioms Reflection.act
#print axioms Reflection.act_some_iff
#print axioms Reflection.involutive
#print axioms chart
#print axioms chart_pole
#print axioms Reflection.change
#print axioms Reflection.change_act

end Andreev.Two
