import CharNormalize
import LeadingTime
import CubicFactors

open Polynomial Andreev.CubicFiber

namespace Andreev.Bit

variable {E : Type} [Field E]

theorem irred_eval_ne {a t : E} (h : Irreducible (Q a t)) (x : E) :
    (Q a t).eval x ≠ 0 := by
  intro hz
  have hdeg := degree_eq_one_of_irreducible_of_root h hz
  rw [degree_Q] at hdeg
  exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg

private theorem charValue_eq_of_cube_ratio (χ : Eˣ →* Multiplicative (ZMod 3))
    {u v z : E} (hu : u ≠ 0) (hv : v ≠ 0) (hr : u / v = z ^ 3) :
    charValue χ u = charValue χ v := by
  have hz : z ≠ 0 := by
    intro hz
    exact div_ne_zero hu hv (by simp [hr, hz])
  let U := Units.mk0 u hu
  let V := Units.mk0 v hv
  let W := Units.mk0 z hz
  have hU : U = W ^ 3 * V := by
    apply Units.ext
    exact (div_eq_iff hv).mp hr
  have hW : χ (W ^ 3) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  change charValue χ (U : E) = charValue χ (V : E)
  rw [charValue_unit, charValue_unit, hU, map_mul, hW, one_mul]

variable {T Y : Type} [Fintype E] [Fintype Y] {y : T → E}

private theorem charValue_row_orbit (s : SideData (I := Y) y)
    (χ : Eˣ →* Multiplicative (ZMod 3)) {t : E} (ht : Irreducible (Q s.a t)) (j : T) :
    charValue χ ((Q s.a t).eval (y j)) =
      charValue χ ((Q s.a t).eval (s.x (s.i j))) := by
  have hne := irred_eval_ne ht (s.x (s.i j))
  rcases s.row_orbit j with h | h | h
  · rw [h]
  · apply charValue_eq_of_cube_ratio χ (irred_eval_ne ht (y j)) hne
    rw [h]
    exact eval_Q_tau_ratio (s.x_ne_pole (s.i j)) hne
  · apply charValue_eq_of_cube_ratio χ (irred_eval_ne ht (y j)) hne
    rw [h]
    exact eval_Q_tau_tau_ratio s.a_ne_zero (s.x_ne_zero (s.i j))
      (s.x_ne_pole (s.i j)) hne

/-- All irreducible cubic columns on a side span the labels pulled back from its orbits. -/
theorem fullCubicSpan (s : SideData (I := Y) y) (hdiv : 3 ∣ Fintype.card E - 1)
    (χ : Eˣ →* Multiplicative (ZMod 3)) (hχ : CubicKernel χ) :
    Submodule.span (ZMod 3)
      (Set.range (fun (t : {a : E // Irreducible (Q s.a a)}) (j : T) =>
        charValue χ ((Q s.a t.val).eval (y j)))) =
      LinearMap.range (pull s.i) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    refine LinearMap.mem_range.mpr ⟨fun k => charValue χ ((Q s.a t.val).eval (s.x k)), ?_⟩
    funext j
    exact (charValue_row_orbit s χ t.property j).symm
  · obtain ⟨S, hirred, u, hu, hspan⟩ :=
      row_columns_span s.a_ne_zero s.x s.x_ne_zero s.x_ne_pole s.moved s.distinct_orbits
        s.i y s.row_orbit hdiv s.degree_eq s.c_pos s.degree_le s.degree_small χ
        (fun w => (hχ w).mp)
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨t.val, hirred t t.property⟩, ?_⟩
    funext j
    change charValue χ ((Q s.a (t : E)).eval (y j)) = Multiplicative.toAdd (χ (u t j))
    rw [← hu t j, charValue_unit]

#print axioms irred_eval_ne
#print axioms fullCubicSpan

end Andreev.Bit
