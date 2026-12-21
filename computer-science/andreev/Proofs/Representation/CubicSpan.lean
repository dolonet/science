import CubicProduct
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped BigOperators

namespace Andreev.PowerTest

/-- The cubic-character columns of a sufficiently large parameter set span all
labels on the chosen rows. The kernel condition identifies the trivial
character value with a cube in the group of field units. -/
theorem cubic_columns_span {I E : Type*} [Fintype I] [Field E] [Fintype E]
    (s g : I → E) (hs : Function.Injective s) (hg : ∀ i, g i ≠ 0) {c d : ℕ}
    (hdiv : 3 ∣ Fintype.card E - 1) (hd : d = 3 * c) (hc : 0 < c)
    (hdegree : 2 * Fintype.card I ≤ d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card E))
    (S : Finset E) (hsize : 2 * Fintype.card E - 2 ≤ 3 * S.card)
    (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3)
    (u : S → I → Eˣ) (hu : ∀ t i, (u t i : E) = g i * (s i - (t : E))) :
    Submodule.span (ZMod 3) (Set.range fun (t : S) (i : I) => Multiplicative.toAdd (χ (u t i))) =
      ⊤ := by
  classical
  let col : S → I → ZMod 3 := fun t i => Multiplicative.toAdd (χ (u t i))
  change Submodule.span (ZMod 3) (Set.range col) = ⊤
  by_contra hproper
  obtain ⟨f, hf, hker⟩ :=
    (Submodule.span (ZMod 3) (Set.range col)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr hproper)
  have hcol (t : S) : f (col t) = 0 :=
    LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self t)))

  let e : I → I → ZMod 3 := fun i => Pi.single i (1 : ZMod 3)
  let a : I → ℕ := fun i => (f (e i)).val
  have ha (i : I) : a i ≤ 2 := Nat.le_of_lt_succ (ZMod.val_lt (f (e i)))
  have haCast (i : I) : (a i : ZMod 3) = f (e i) := ZMod.natCast_zmod_val _
  have hdecomp (x : I → ZMod 3) : (∑ i, x i • e i) = x := by
    simp only [e, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact Finset.univ_sum_single x
  have hlinear (x : I → ZMod 3) : f x = ∑ i, f (e i) * x i := calc
    f x = f (∑ i, x i • e i) := congrArg f (hdecomp x).symm
    _ = ∑ i, f (e i) * x i := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

  -- A zero evaluation by f makes the character of the weighted product trivial.
  have hcubes : ∀ t ∈ S, ∃ v : E, v ≠ 0 ∧ (∏ i, (g i * (s i - t)) ^ a i) = v ^ 3 := by
    intro t ht
    let w : Eˣ := ∏ i, (u ⟨t, ht⟩ i) ^ a i
    have hχw : χ w = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (χ (∏ i, (u ⟨t, ht⟩ i) ^ a i)) = 0
      simp only [map_prod, toAdd_prod, map_pow, toAdd_pow, nsmul_eq_mul]
      change (∑ i, (a i : ZMod 3) * col ⟨t, ht⟩ i) = 0
      simpa only [haCast, ← hlinear] using hcol ⟨t, ht⟩
    obtain ⟨v, hv⟩ := hχ w hχw
    have hw : (w : E) = ∏ i, (g i * (s i - t)) ^ a i := by
      simp only [w, Units.coe_prod, Units.val_pow_eq_pow_val, hu]
    refine ⟨(v : E), Units.ne_zero v, ?_⟩
    rw [← hw, hv, Units.val_pow_eq_pow_val]

  have hzero := cubic_product_exponents_eq_zero s g a hs hg ha hdiv hd hc hdegree hsmall
    S hsize hcubes
  have hcoeff (i : I) : f (e i) = 0 := by
    rw [← haCast i, hzero i, Nat.cast_zero]
  apply hf
  apply LinearMap.ext
  intro x
  change f x = 0
  rw [hlinear x]
  simp only [hcoeff, zero_mul, Finset.sum_const_zero]

end Andreev.PowerTest

#print axioms Andreev.PowerTest.cubic_columns_span
