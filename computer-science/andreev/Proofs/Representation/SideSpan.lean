import Fractions
import CauchyRows

open scoped BigOperators
open Finset Polynomial
open Andreev.CubicFiber

namespace Andreev.Trace

theorem side_span {K T I F Y : Type} [Field K] [Fintype K] [Fintype I] [Field F]
    [Algebra F K] [AddCommGroup Y] [Module F Y] {x : T → K}
    (side : SideData (I := I) x) (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ)
    (U : Submodule F (T → Y)) (hin : LinearMap.range (pullLabels F Y side.i) ≤ U)
    (S : Finset K[X]) (hsize : 3 * (Fintype.card I + S.card) ≤ 2 * Fintype.card K - 2) :
    LinearMap.range (pullLabels F Y side.i) ≤
      Submodule.span F (Fraction.col '' {z : Fraction x ℓ U | z.q ∉ S}) := by
  classical
  have hG : G side.a ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  have hdegreeG : (G side.a).natDegree = 2 := by
    unfold G
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  have hQ : Function.Injective (Q side.a) := by
    intro t u he
    exact C_injective (mul_right_cancel₀ hG (sub_right_inj.mp he))
  obtain ⟨B, hBsize, hBirred⟩ := exists_irreducible_cubics side.a_ne_zero
  let good := B.filter (fun t => Q side.a t ∉ S)
  let bad := B.filter (fun t => Q side.a t ∈ S)
  have hforbidden : bad.card ≤ S.card := by
    rw [← card_image_of_injective bad hQ]
    apply card_le_card
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp ht).2
  have hsplit : bad.card + good.card = B.card :=
    filter_card_add_filter_neg_card_eq_card (s := B) (fun t => Q side.a t ∈ S)
  have hcount : Fintype.card I ≤ good.card := by omega
  have hirred (t : K) (ht : t ∈ good) : Irreducible (Q side.a t) :=
    hBirred t (mem_filter.mp ht).1
  have hregular (t : K) (ht : t ∈ good) (y : K) : (Q side.a t).eval y ≠ 0 := by
    intro hz
    have hdeg := degree_eq_one_of_irreducible_of_root (hirred t ht) hz
    rw [degree_Q] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
  let s (i : I) := phi side.a (side.x i)
  have hsinj : Function.Injective s :=
    phi_injective_on_orbit_representatives side.a_ne_zero side.x
      side.x_ne_zero side.x_ne_pole side.moved side.distinct_orbits
  have hdisjoint (i : I) (t : K) (ht : t ∈ good) : s i ≠ t :=
    fun he => hregular t ht (side.x i)
      ((eval_Q_eq_zero_iff (side.x_ne_zero i) (side.x_ne_pole i)).mpr he)
  -- Each row has the same value of phi as its orbit representative.
  have hrow (j : T) : x j ≠ 0 ∧ x j ≠ side.a ∧ phi side.a (x j) = s (side.i j) := by
    have hbase : side.x (side.i j) ≠ 0 ∧ side.x (side.i j) ≠ side.a ∧
        phi side.a (side.x (side.i j)) = s (side.i j) :=
      ⟨side.x_ne_zero _, side.x_ne_pole _, rfl⟩
    have hstep {z : K} (hz : z ≠ 0 ∧ z ≠ side.a ∧ phi side.a z = s (side.i j)) :
        tau side.a z ≠ 0 ∧ tau side.a z ≠ side.a ∧
          phi side.a (tau side.a z) = s (side.i j) :=
      ⟨tau_ne_zero side.a_ne_zero hz.2.1, tau_ne_a side.a_ne_zero hz.1 hz.2.1,
        (phi_tau side.a_ne_zero hz.1 hz.2.1).trans hz.2.2⟩
    rcases side.row_orbit j with hj | hj | hj
    · rw [hj]
      exact hbase
    · rw [hj]
      exact hstep hbase
    · rw [hj]
      exact hstep (hstep hbase)
  intro f hf
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hf
  let lift (i : I) := Function.surjInv hs (v i)
  obtain ⟨a, ha⟩ := cauchy_rows s hsinj good hcount hdisjoint lift
  let col (t : K) := pullLabels F Y side.i (fun i => ℓ (a t / (s i - t)))
  have hsum : pullLabels F Y side.i v = ∑ t in good, col t := by
    funext j
    rw [Finset.sum_apply]
    change v (side.i j) = ∑ t in good, ℓ (a t / (s (side.i j) - t))
    rw [← map_sum, ← ha]
    exact (Function.rightInverse_surjInv hs (v (side.i j))).symm
  rw [hsum]
  apply Submodule.sum_mem
  intro t ht
  by_cases hzero : a t = 0
  · have hc : col t = 0 := by funext j; simp [col, pullLabels, hzero]
    rw [hc]
    exact Submodule.zero_mem _
  let w := C (a t) * G side.a
  have hratio (j : T) : w.eval (x j) / (Q side.a t).eval (x j) =
      a t / (s (side.i j) - t) := by
    obtain ⟨hx0, hxa, hphi⟩ := hrow j
    change (C (a t) * G side.a).eval (x j) / (Q side.a t).eval (x j) =
      a t / (s (side.i j) - t)
    rw [eval_mul, eval_C, eval_Q_affine hx0 hxa, hphi]
    simp only [G, eval_mul, eval_X, eval_sub, eval_C]
    rw [mul_comm (x j * (x j - side.a)) (s (side.i j) - t)]
    exact mul_div_mul_right _ _ (mul_ne_zero hx0 (sub_ne_zero.mpr hxa))
  have hcol : (fun j => ℓ (w.eval (x j) / (Q side.a t).eval (x j))) = col t := by
    funext j
    exact congrArg ℓ (hratio j)
  let z : Fraction x ℓ U :=
    { q := Q side.a t
      w := w
      monic := monic_Q _ _
      irred := hirred t ht
      degree := natDegree_Q _ _
      num := ⟨mul_ne_zero (C_ne_zero.mpr hzero) hG,
        natDegree_mul_le.trans_lt (by simp [hdegreeG])⟩
      regular := fun j => hregular t ht (x j)
      mem := hcol ▸ (hin (LinearMap.mem_range_self _ _)) }
  apply Submodule.subset_span
  exact ⟨z, (mem_filter.mp ht).2, hcol⟩

end Andreev.Trace

#print axioms Andreev.Trace.side_span
