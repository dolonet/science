import CubicFiber
import CubicSpan

open Polynomial

namespace Andreev.CubicFiber

variable {E : Type*} [Field E]

/-- At each row outside the poles the values in the pencil are affine in
the parameter, with nonzero coefficient on the parameter. -/
theorem eval_Q_affine {a x : E} (hx₀ : x ≠ 0) (hx : x ≠ a) (t : E) :
    (Q a t).eval x = (x * (x - a)) * (phi a x - t) := by
  rw [eval_Q, phi, mul_sub (x * (x - a)), mul_div_cancel₀ _ (mul_ne_zero hx₀ (sub_ne_zero.mpr hx))]
  ring

/-- Distinct orbit representatives give distinct parameters for their
three-point fibers. -/
theorem phi_injective_on_orbit_representatives {I : Type*} {a : E} (ha : a ≠ 0)
    (x : I → E) (hzero : ∀ i, x i ≠ 0) (hpole : ∀ i, x i ≠ a)
    (hmoved : ∀ i, tau a (x i) ≠ x i)
    (horbit : ∀ i j, (x i = x j ∨ x i = tau a (x j) ∨ x i = tau a (tau a (x j))) → i = j) :
    Function.Injective (fun i => phi a (x i)) := by
  intro i j h
  have hr := (eval_Q_eq_zero_iff (hzero i) (hpole i)).mpr h
  exact horbit i j ((eval_Q_eq_zero_iff_orbit ha (hzero j) (hpole j) (hmoved j)).mp hr)

/-- The columns from the irreducible fibers span all labels on one set of
distinct three-point orbits. -/
theorem orbit_columns_span {I : Type*} [Fintype I] [Fintype E] {a : E} (ha : a ≠ 0)
    (x : I → E) (hzero : ∀ i, x i ≠ 0) (hpole : ∀ i, x i ≠ a)
    (hmoved : ∀ i, tau a (x i) ≠ x i)
    (horbit : ∀ i j, (x i = x j ∨ x i = tau a (x j) ∨ x i = tau a (tau a (x j))) → i = j)
    {c d : ℕ} (hdiv : 3 ∣ Fintype.card E - 1) (hd : d = 3 * c) (hc : 0 < c)
    (hdegree : 2 * Fintype.card I ≤ d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card E))
    (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3) :
    ∃ S : Finset E, (∀ t ∈ S, Irreducible (Q a t)) ∧
      ∃ u : S → I → Eˣ, (∀ t i, (u t i : E) = (Q a (t : E)).eval (x i)) ∧
        Submodule.span (ZMod 3)
          (Set.range fun (t : S) (i : I) => Multiplicative.toAdd (χ (u t i))) = ⊤ := by
  classical
  obtain ⟨S, hsize, hirred⟩ := exists_irreducible_cubics ha
  have hne (t : S) (i : I) : (Q a (t : E)).eval (x i) ≠ 0 := by
    intro hz
    have hdeg := degree_eq_one_of_irreducible_of_root (hirred t t.property) hz
    rw [degree_Q] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
  let u (t : S) (i : I) : Eˣ := Units.mk0 _ (hne t i)
  have hval (t : S) (i : I) : (u t i : E) = (Q a (t : E)).eval (x i) := Units.val_mk0 _
  refine ⟨S, hirred, u, hval, ?_⟩
  let s (i : I) := phi a (x i)
  let g (i : I) := x i * (x i - a)
  have hs : Function.Injective s :=
    phi_injective_on_orbit_representatives ha x hzero hpole hmoved horbit
  have hg (i : I) : g i ≠ 0 := mul_ne_zero (hzero i) (sub_ne_zero.mpr (hpole i))
  refine Andreev.PowerTest.cubic_columns_span s g hs hg hdiv hd hc hdegree hsmall
    S hsize χ hχ u (fun t i => ?_)
  rw [hval]
  exact eval_Q_affine (hzero i) (hpole i) t

#print axioms eval_Q_affine
#print axioms phi_injective_on_orbit_representatives
#print axioms orbit_columns_span

end Andreev.CubicFiber
