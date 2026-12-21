import OrbitPool

namespace Andreev.Subfield

open Finset Polynomial
open scoped BigOperators

private theorem fixed_power_count {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (hm : 1 < m) :
    (univ.filter (fun z : K => z ^ m = z)).card ≤ m := by
  let f : K[X] := X ^ m - X
  have hlt : (X : K[X]).natDegree < (X ^ m : K[X]).natDegree := by
    simpa only [natDegree_X, natDegree_X_pow] using hm
  have hdeg : f.natDegree = m :=
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _)
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (hdeg.symm ▸ hm)
  calc
    _ ≤ f.natDegree := by
      apply card_le_degree_of_subset_roots
      intro z hz
      exact (mem_roots hf).mpr (by simp [f, (mem_filter.mp (mem_val.mp hz)).2])
    _ = m := hdeg

private theorem sum_powers_le {P : ℕ} (hP : 2 ≤ P) (n : ℕ) :
    (∑ j in range n, P ^ (j + 1)) ≤ P ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ P (n + 1)]
    calc
      _ ≤ P ^ (n + 1) * 2 := by omega
      _ ≤ P ^ (n + 1) * P := Nat.mul_le_mul_left _ hP

/-- Bound the union of fixed-point sets for exponents `P^1, …, P^(r / 2)`. -/
theorem short_count {K : Type} [Field K] [Fintype K] [DecidableEq K] {P r : ℕ}
    (hP : 2 ≤ P) (hr : 2 ≤ r) :
    (univ.filter (fun z : K => ∃ j : Fin (r / 2), z ^ (P ^ (j.val + 1)) = z)).card
      ≤ P ^ (r - 1) := by
  classical
  let fixed (j : Fin (r / 2)) := univ.filter (fun z : K => z ^ (P ^ (j.val + 1)) = z)
  have hcover : (univ.filter (fun z : K => ∃ j : Fin (r / 2), z ^ (P ^ (j.val + 1)) = z))
      ⊆ univ.biUnion fixed := by
    intro z hz
    obtain ⟨j, hj⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ z, hj⟩⟩
  calc
    _ ≤ (univ.biUnion fixed).card := card_le_card hcover
    _ ≤ ∑ j : Fin (r / 2), (fixed j).card := card_biUnion_le
    _ ≤ ∑ j : Fin (r / 2), P ^ (j.val + 1) := by
      exact sum_le_sum fun j _ => fixed_power_count (Nat.one_lt_pow (by omega) (by omega))
    _ ≤ P ^ (r - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => P ^ (j + 1))]
      by_cases h : r = 2
      · subst r
        simp [sum_range_succ]
      · exact (sum_powers_le hP _).trans (pow_le_pow_right (by omega) (by omega))

#print axioms Andreev.Subfield.short_count

end Andreev.Subfield
