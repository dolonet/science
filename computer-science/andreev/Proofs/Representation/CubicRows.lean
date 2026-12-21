import CubicOrbit

open Polynomial

namespace Andreev.CubicFiber

/-- Pull a label on orbit representatives back to the rows on their orbits. -/
def pull {I T : Type*} (i : T → I) : (I → ZMod 3) →ₗ[ZMod 3] (T → ZMod 3) where
  toFun f j := f (i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E : Type*} [Field E]

private theorem character_eq_of_cube_ratio (χ : Eˣ →* Multiplicative (ZMod 3))
    {u v : Eˣ} {z : E} (h : (u : E) / (v : E) = z ^ 3) : χ u = χ v := by
  have hz : z ≠ 0 := by
    intro hz
    exact div_ne_zero (Units.ne_zero u) (Units.ne_zero v) (by simp [h, hz])
  let w := Units.mk0 z hz
  have hu : u = w ^ 3 * v := by
    apply Units.ext
    exact (div_eq_iff (Units.ne_zero v)).mp h
  have hw : χ (w ^ 3) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  rw [hu, map_mul, hw, one_mul]

/-- Pulling the columns from one side back to all its rows spans precisely
the labels obtained from that side's orbits. -/
theorem row_columns_span {I T : Type*} [Fintype I] [Fintype E] {a : E} (ha : a ≠ 0)
    (x : I → E) (hzero : ∀ i, x i ≠ 0) (hpole : ∀ i, x i ≠ a)
    (hmoved : ∀ i, tau a (x i) ≠ x i)
    (horbit : ∀ i j, (x i = x j ∨ x i = tau a (x j) ∨ x i = tau a (tau a (x j))) → i = j)
    (i : T → I) (y : T → E)
    (hrow : ∀ j, y j = x (i j) ∨ y j = tau a (x (i j)) ∨ y j = tau a (tau a (x (i j))))
    {c d : ℕ} (hdiv : 3 ∣ Fintype.card E - 1) (hd : d = 3 * c) (hc : 0 < c)
    (hdegree : 2 * Fintype.card I ≤ d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card E))
    (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3) :
    ∃ S : Finset E, (∀ t ∈ S, Irreducible (Q a t)) ∧
      ∃ u : S → T → Eˣ, (∀ t j, (u t j : E) = (Q a (t : E)).eval (y j)) ∧
        Submodule.span (ZMod 3)
          (Set.range fun (t : S) (j : T) => Multiplicative.toAdd (χ (u t j))) =
            LinearMap.range (pull i) := by
  obtain ⟨S, hirred, v, hv, hspan⟩ :=
    orbit_columns_span ha x hzero hpole hmoved horbit hdiv hd hc hdegree hsmall χ hχ
  have hne (t : S) (j : T) : (Q a (t : E)).eval (y j) ≠ 0 := by
    intro hz
    have hdeg := degree_eq_one_of_irreducible_of_root (hirred t t.property) hz
    rw [degree_Q] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
  let u (t : S) (j : T) : Eˣ := Units.mk0 _ (hne t j)
  have hu (t : S) (j : T) : (u t j : E) = (Q a (t : E)).eval (y j) := Units.val_mk0 _
  have hlabel (t : S) (j : T) : χ (u t j) = χ (v t (i j)) := by
    have hval {z : E} (hr : (Q a (t : E)).eval (y j) / (Q a (t : E)).eval (x (i j)) = z ^ 3) :
        χ (u t j) = χ (v t (i j)) :=
      character_eq_of_cube_ratio χ (by rw [hu, hv]; exact hr)
    have hvne : (Q a (t : E)).eval (x (i j)) ≠ 0 := hv t (i j) ▸ Units.ne_zero (v t (i j))
    rcases hrow j with he | he | he
    · apply congrArg χ
      apply Units.ext
      rw [hu, hv, he]
    · apply hval
      rw [he]
      exact eval_Q_tau_ratio (hpole (i j)) hvne
    · apply hval
      rw [he]
      exact eval_Q_tau_tau_ratio ha (hzero (i j)) (hpole (i j)) hvne
  refine ⟨S, hirred, u, hu, ?_⟩
  let col (t : S) (k : I) := Multiplicative.toAdd (χ (v t k))
  have hcol : (fun (t : S) (j : T) => Multiplicative.toAdd (χ (u t j))) = pull i ∘ col := by
    funext t j
    exact congrArg Multiplicative.toAdd (hlabel t j)
  change Submodule.span (ZMod 3) (Set.range col) = ⊤ at hspan
  rw [hcol, Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top]

#print axioms pull
#print axioms row_columns_span

end Andreev.CubicFiber
