import OrbitRows

open scoped BigOperators
open Finset Polynomial Andreev.CubicFiber Andreev.Trace

namespace Andreev.Bit

variable {K F T I J Y : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
  [Field F] [Algebra F K] [AddCommGroup Y] [Module F Y] {x : T → K}

private noncomputable def sideColumn (side : OrbitRows (I := I) x) (ℓ : K →ₗ[F] Y)
    (j : Params side.a × K) : T → Y :=
  pullLabels F Y side.i (fun i => ℓ (j.2 / (phi side.a (side.x i) - j.1.val)))

private theorem row_phi (side : OrbitRows (I := I) x) (t : T) :
    x t ≠ 0 ∧ x t ≠ side.a ∧ phi side.a (x t) = phi side.a (side.x (side.i t)) := by
  let s := phi side.a (side.x (side.i t))
  have hbase : side.x (side.i t) ≠ 0 ∧ side.x (side.i t) ≠ side.a ∧
      phi side.a (side.x (side.i t)) = s :=
    ⟨side.x_ne_zero _, side.x_ne_pole _, rfl⟩
  have hstep {z : K} (hz : z ≠ 0 ∧ z ≠ side.a ∧ phi side.a z = s) :
      tau side.a z ≠ 0 ∧ tau side.a z ≠ side.a ∧ phi side.a (tau side.a z) = s :=
    ⟨tau_ne_zero side.a_ne_zero hz.2.1, tau_ne_a side.a_ne_zero hz.1 hz.2.1,
      (phi_tau side.a_ne_zero hz.1 hz.2.1).trans hz.2.2⟩
  rcases side.row_orbit t with ht | ht | ht
  · rw [ht]
    exact hbase
  · rw [ht]
    exact hstep hbase
  · rw [ht]
    exact hstep (hstep hbase)

private theorem sideColumn_eq (side : OrbitRows (I := I) x) (ℓ : K →ₗ[F] Y)
    (j : Params side.a × K) :
    (fun t => ℓ ((C j.2 * G side.a).eval (x t) / (Q side.a j.1.val).eval (x t))) =
      sideColumn side ℓ j := by
  funext t
  obtain ⟨hx0, hxa, hphi⟩ := row_phi side t
  change ℓ ((C j.2 * G side.a).eval (x t) / (Q side.a j.1.val).eval (x t)) =
    ℓ (j.2 / (phi side.a (side.x (side.i t)) - j.1.val))
  congr 1
  rw [eval_mul, eval_C, eval_Q_affine hx0 hxa, hphi]
  simp only [G, eval_mul, eval_X, eval_sub, eval_C]
  rw [mul_comm (x t * (x t - side.a)) (phi side.a (side.x (side.i t)) - j.1.val)]
  exact mul_div_mul_right _ _ (mul_ne_zero hx0 (sub_ne_zero.mpr hxa))

private theorem side_orbit_fraction_span (side : OrbitRows (I := I) x) (ℓ : K →ₗ[F] Y)
    (hs : Function.Surjective ℓ) (S : Finset K[X]) (hsize : 2 * (3 * S.card + 4) ≤ Fintype.card K) :
    Submodule.span F (sideColumn side ℓ '' {j | Q side.a j.1.val ∉ S}) =
      LinearMap.range (pullLabels F Y side.i) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    exact LinearMap.mem_range_self _ _
  have hG : G side.a ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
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
  have hcount : Fintype.card I ≤ good.card := by
    have := side.slots hsize
    omega
  have hirred (t : K) (ht : t ∈ good) : Irreducible (Q side.a t) :=
    hBirred t (mem_filter.mp ht).1
  let s (i : I) := phi side.a (side.x i)
  have hsinj : Function.Injective s :=
    phi_injective_on_orbit_representatives side.a_ne_zero side.x
      side.x_ne_zero side.x_ne_pole side.moved side.distinct_orbits
  have hdisjoint (i : I) (t : K) (ht : t ∈ good) : s i ≠ t := by
    intro he
    have hz := (eval_Q_eq_zero_iff (side.x_ne_zero i) (side.x_ne_pole i)).mpr he
    have hdeg := degree_eq_one_of_irreducible_of_root (hirred t ht) hz
    rw [degree_Q] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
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
  exact Submodule.subset_span ⟨(⟨t, hirred t ht⟩, a t), (mem_filter.mp ht).2, rfl⟩

theorem orbit_fraction_span (l : OrbitRows (I := I) x) (r : OrbitRows (I := J) x)
    (ℓ : K →ₗ[F] Y) (hs : Function.Surjective ℓ) (S : Finset K[X])
    (le : 2 * (3 * S.card + 4) ≤ Fintype.card K) :
    Submodule.span F (fractionColumn l.a r.a x ℓ '' {j | fractionDen l.a r.a j ∉ S}) =
      Andreev.Trace.labels F Y l.i r.i := by
  have hl (j : Params l.a × K) :
      fractionColumn l.a r.a x ℓ (Sum.inl j.1, j.2) = sideColumn l ℓ j :=
    sideColumn_eq l ℓ j
  have hr (j : Params r.a × K) :
      fractionColumn l.a r.a x ℓ (Sum.inr j.1, j.2) = sideColumn r ℓ j :=
    sideColumn_eq r ℓ j
  have himage :
      fractionColumn l.a r.a x ℓ '' {j | fractionDen l.a r.a j ∉ S} =
        (sideColumn l ℓ '' {j | Q l.a j.1.val ∉ S}) ∪
          (sideColumn r ℓ '' {j | Q r.a j.1.val ∉ S}) := by
    ext f
    constructor
    · rintro ⟨⟨p, c⟩, hp, rfl⟩
      cases p with
      | inl t => exact Or.inl ⟨(t, c), hp, (hl (t, c)).symm⟩
      | inr t => exact Or.inr ⟨(t, c), hp, (hr (t, c)).symm⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨(Sum.inl j.1, j.2), hj, hl j⟩
      · exact ⟨(Sum.inr j.1, j.2), hj, hr j⟩
  rw [himage, Submodule.span_union, side_orbit_fraction_span l ℓ hs S le,
    side_orbit_fraction_span r ℓ hs S le]
  rfl

#print axioms orbit_fraction_span

end Andreev.Bit
