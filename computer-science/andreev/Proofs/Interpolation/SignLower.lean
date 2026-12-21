import SignProduct
import PowerTest

open Polynomial Finset

namespace Andreev.Signs

theorem sign_lower {K : Type} [Field K] [Fintype K] (H : K[X]) (hne : H ≠ 0)
    {d : ℕ} (deg : H.natDegree ≤ d) (S : Finset K) (size : d ≤ S.card)
    {u : ℝ} (unit : u ^ 2 = 1)
    (same : ∀ x ∈ S, ∀ y ∈ S, H.eval (x - y) ≠ 0 → signValue (H.eval (x - y)) = u) :
    (S.card : ℝ) * ((S.card : ℝ) - d) ^ 2 ≤
      ∑ x : K, (∑ y ∈ S, signValue (H.eval (x - y))) ^ 2 := by
  classical
  calc
    _ = ∑ _x ∈ S, ((S.card : ℝ) - d) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (∑ y ∈ S, signValue (H.eval (x - y))) ^ 2 := by
      apply sum_le_sum
      intro x hx
      let zeros := S.filter fun y => H.eval (x - y) = 0
      let nonzeros := S.filter fun y => H.eval (x - y) ≠ 0
      have hzeros : zeros.card ≤ d := by
        calc
          zeros.card ≤ H.roots.toFinset.card := by
            refine card_le_card_of_inj_on (fun y => x - y) ?_ ?_
            · intro y hy
              exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (mem_filter.mp hy).2)
            · intro a _ b _ hab
              exact sub_right_inj.mp hab
          _ ≤ Multiset.card H.roots := Multiset.toFinset_card_le _
          _ ≤ H.natDegree := card_roots' H
          _ ≤ d := deg
      have partition : zeros.card + nonzeros.card = S.card :=
        filter_card_add_filter_neg_card_eq_card (s := S) (fun y => H.eval (x - y) = 0)
      have hcount : (S.card : ℝ) - d ≤ (nonzeros.card : ℝ) := by
        have hpartition : (zeros.card : ℝ) + (nonzeros.card : ℝ) = S.card := by
          exact_mod_cast partition
        have hzeros' : (zeros.card : ℝ) ≤ d := by exact_mod_cast hzeros
        linarith
      have hnonneg : 0 ≤ (S.card : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast size)
      have hsum : (∑ y ∈ S, signValue (H.eval (x - y))) = (nonzeros.card : ℝ) * u := by
        calc
          _ = ∑ y ∈ nonzeros, signValue (H.eval (x - y)) := by
            symm
            apply sum_filter_of_ne
            intro y _ hsign hzero
            exact hsign (by simp [signValue, hzero])
          _ = ∑ _y ∈ nonzeros, u :=
            sum_congr rfl fun y hy => same x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [hsum, mul_pow, unit, mul_one]
      exact pow_le_pow_left hnonneg hcount 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _

end Andreev.Signs

#print axioms Andreev.Signs.sign_lower
