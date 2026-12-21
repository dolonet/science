import JumpBuild

open scoped BigOperators
open Finset Polynomial Andreev.CubicFiber

namespace Andreev.Trace.Nine

theorem full_span {K T Y : Type} [Field K] [Fintype K] [Fintype T]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [AddCommGroup Y] [Module (ZMod p) Y]
    (x : T → K) (hn : ∀ t, x t ≠ 0) (ho : ∀ t, x t ≠ 1)
    (hi : Function.Injective (fun t => phi 1 (x t)))
    (ℓ : K →ₗ[ZMod p] Y) (hs : Function.Surjective ℓ)
    (S : Finset K[X]) (hsize : 3 * (Fintype.card T + S.card) ≤ 2 * Fintype.card K - 2) :
    Submodule.span (ZMod p) (Fraction.col '' {z : Fraction x ℓ ⊤ | z.q ∉ S}) = ⊤ := by
  classical
  have hG : G (1 : K) ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  have hdegreeG : (G (1 : K)).natDegree = 2 := by
    unfold G
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  have hQ : Function.Injective (Q (1 : K)) := by
    intro t u he
    exact C_injective (mul_right_cancel₀ hG (sub_right_inj.mp he))
  obtain ⟨B, hBsize, hBirred⟩ := exists_irreducible_cubics (one_ne_zero : (1 : K) ≠ 0)
  let good := B.filter (fun t => Q 1 t ∉ S)
  let bad := B.filter (fun t => Q 1 t ∈ S)
  have hforbidden : bad.card ≤ S.card := by
    rw [← card_image_of_injective bad hQ]
    apply card_le_card
    intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp ht).2
  have hsplit : bad.card + good.card = B.card :=
    filter_card_add_filter_neg_card_eq_card (s := B) (fun t => Q 1 t ∈ S)
  have hcount : Fintype.card T ≤ good.card := by omega
  have hirred (t : K) (ht : t ∈ good) : Irreducible (Q 1 t) :=
    hBirred t (mem_filter.mp ht).1
  have hregular (t : K) (ht : t ∈ good) (y : K) : (Q 1 t).eval y ≠ 0 := by
    intro hz
    have hdeg := degree_eq_one_of_irreducible_of_root (hirred t ht) hz
    rw [degree_Q] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
  let s (i : T) := phi 1 (x i)
  have hdisjoint (i : T) (t : K) (ht : t ∈ good) : s i ≠ t :=
    fun he => hregular t ht (x i) ((eval_Q_eq_zero_iff (hn i) (ho i)).mpr he)
  apply top_unique
  intro v _
  let lift (i : T) := Function.surjInv hs (v i)
  obtain ⟨a, ha⟩ := cauchy_rows s hi good hcount hdisjoint lift
  let col (t : K) (j : T) := ℓ (a t / (s j - t))
  have hsum : v = ∑ t in good, col t := by
    funext j
    rw [Finset.sum_apply]
    change v j = ∑ t in good, ℓ (a t / (s j - t))
    rw [← map_sum, ← ha]
    exact (Function.rightInverse_surjInv hs (v j)).symm
  rw [hsum]
  apply Submodule.sum_mem
  intro t ht
  by_cases hzero : a t = 0
  · have hc : col t = 0 := by funext j; simp [col, hzero]
    rw [hc]
    exact Submodule.zero_mem _
  let w := C (a t) * G 1
  have hcol : (fun j => ℓ (w.eval (x j) / (Q 1 t).eval (x j))) = col t := by
    funext j
    apply congrArg ℓ
    change (C (a t) * G 1).eval (x j) / (Q 1 t).eval (x j) = a t / (s j - t)
    rw [eval_mul, eval_C, eval_Q_affine (hn j) (ho j)]
    change a t * (G 1).eval (x j) / (x j * (x j - 1) * (s j - t)) = _
    simp only [G, eval_mul, eval_X, eval_sub, eval_C]
    rw [mul_comm (x j * (x j - 1)) (s j - t)]
    exact mul_div_mul_right _ _ (mul_ne_zero (hn j) (sub_ne_zero.mpr (ho j)))
  let z : Fraction x ℓ ⊤ :=
    { q := Q 1 t
      w := w
      monic := monic_Q _ _
      irred := hirred t ht
      degree := natDegree_Q _ _
      num := ⟨mul_ne_zero (C_ne_zero.mpr hzero) hG,
        natDegree_mul_le.trans_lt (by simp [hdegreeG])⟩
      regular := fun j => hregular t ht (x j)
      mem := Submodule.mem_top }
  apply Submodule.subset_span
  exact ⟨z, (mem_filter.mp ht).2, hcol⟩

end Andreev.Trace.Nine

#print axioms Andreev.Trace.Nine.full_span
