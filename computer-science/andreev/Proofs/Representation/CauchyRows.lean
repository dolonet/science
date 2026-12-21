import CubicSides

open scoped BigOperators
open Finset Polynomial

namespace Andreev.Trace

private theorem cauchy_rows_square {K I J : Type} [Field K] [Fintype K]
    [Fintype I] [Fintype J] (s : I → K) (hs : Function.Injective s)
    (t : J → K) (ht : Function.Injective t) (hcard : Fintype.card I = Fintype.card J)
    (hne : ∀ i j, s i ≠ t j) (v : I → K) :
    ∃ a : J → K, ∀ i, v i = ∑ j, a j / (s i - t j) := by
  classical
  let F : (J → K) → (I → K) := fun a i => ∑ j, a j / (s i - t j)
  have hker (a : J → K) (ha : ∀ i, F a i = 0) : a = 0 := by
    funext j
    let Q (k : J) : K[X] := ∏ l in univ.erase k, (X - C (t l))
    let P : K[X] := ∑ k, C (a k) * Q k
    -- Clear the common denominator and bound the degree of the numerator.
    have hdegree : P.natDegree ≤ Fintype.card J - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro k _
      calc
        (C (a k) * Q k).natDegree ≤ (C (a k)).natDegree + (Q k).natDegree :=
          natDegree_mul_le
        _ = Fintype.card J - 1 := by
          dsimp [Q]
          rw [natDegree_prod _ _ (fun l _ => X_sub_C_ne_zero (t l))]
          simp [card_erase_of_mem]
    have hroots (i : I) : P.eval (s i) = 0 := by
      let d : K := ∏ l, (s i - t l)
      have hd (k : J) : d = (Q k).eval (s i) * (s i - t k) := by
        simpa [Q, eval_prod, d] using
          (prod_erase_mul univ (fun l => s i - t l) (mem_univ k)).symm
      change (∑ k, C (a k) * Q k).eval (s i) = 0
      rw [eval_finset_sum, ← mul_zero d, ← ha i]
      change (∑ k, (C (a k) * Q k).eval (s i)) = d * ∑ k, a k / (s i - t k)
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [eval_mul, eval_C, hd k, div_eq_mul_inv]
      have hcancel := mul_inv_cancel (sub_ne_zero_of_ne (hne i k))
      calc
        a k * (Q k).eval (s i) = (Q k).eval (s i) * (a k * 1) := by rw [mul_one, mul_comm]
        _ = (Q k).eval (s i) * (s i - t k) * (a k * (s i - t k)⁻¹) := by
          rw [← hcancel]
          ac_rfl
    have hP : P = 0 := by
      by_contra hp
      have hsubset : univ.image s ⊆ P.roots.toFinset := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroots i))
      have hbound : Fintype.card I ≤ P.natDegree := calc
        Fintype.card I = (univ.image s).card := (card_image_of_injective univ hs).symm
        _ ≤ P.roots.toFinset.card := card_le_card hsubset
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
      have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
      omega
    -- At a pole, all summands except the one for that pole vanish.
    have hpole : P.eval (t j) = a j * (Q j).eval (t j) := by
      simp only [P, eval_finset_sum, eval_mul, eval_C]
      refine sum_eq_single j (fun k _ hkj => ?_) (fun hj => (hj (mem_univ j)).elim)
      have hz : (Q k).eval (t j) = 0 := by
        simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hkj, mem_univ j⟩) (sub_self (t j))
      rw [hz, mul_zero]
    have hQ : (Q j).eval (t j) ≠ 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_ne_zero_iff.mpr fun k hk =>
        sub_ne_zero_of_ne (fun heq => (mem_erase.mp hk).1 (ht heq.symm))
    rw [hP, eval_zero] at hpole
    exact (mul_eq_zero.mp hpole.symm).resolve_right hQ
  have hF : Function.Injective F := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    intro i
    have habi : F a i = F b i := congrFun hab i
    change (∑ j, a j / (s i - t j)) = ∑ j, b j / (s i - t j) at habi
    change (∑ j, (a j - b j) / (s i - t j)) = 0
    simp_rw [sub_div, sum_sub_distrib, habi, sub_self]
  have hsize : Fintype.card (J → K) = Fintype.card (I → K) := by
    rw [Fintype.card_fun, Fintype.card_fun, hcard]
  obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF, hsize⟩).2 v
  exact ⟨a, fun i => (congrFun ha i).symm⟩

theorem cauchy_rows {K I : Type} [Field K] [Fintype K] [Fintype I] (s : I → K)
    (hs : Function.Injective s) (S : Finset K) (hS : Fintype.card I ≤ S.card)
    (hne : ∀ i, ∀ t ∈ S, s i ≠ t) (v : I → K) :
    ∃ a : K → K, ∀ i, v i = ∑ t in S, a t / (s i - t) := by
  classical
  obtain ⟨T, hTS, hcard⟩ := le_card_iff_exists_subset_card.mp hS
  have hsize : Fintype.card I = Fintype.card T := by rw [Fintype.card_coe, hcard]
  obtain ⟨a, ha⟩ := cauchy_rows_square s hs (fun t : T => (t : K))
    Subtype.val_injective hsize (fun i t => hne i t (hTS t.property)) v
  let a' (t : K) : K := if ht : t ∈ T then a ⟨t, ht⟩ else 0
  refine ⟨a', fun i => ?_⟩
  have hsub : (∑ t in T, a' t / (s i - t)) = ∑ t in S, a' t / (s i - t) :=
    sum_subset hTS (fun t _ ht => by simp [a', ht])
  rw [← hsub, ← sum_attach T]
  rw [ha i, attach_eq_univ]
  exact sum_congr rfl (fun t _ => by simp [a', t.property])

end Andreev.Trace

#print axioms Andreev.Trace.cauchy_rows
