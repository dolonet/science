import Rounded
import ExactSpec

open Finset
open scoped BigOperators

namespace Andreev.ExactRoute

open Andreev.Word.Rounded (columns mem_columns floor_div_bounds)

variable {X : Type} [Fintype X] [DecidableEq X]

def score (R : X → Finset X) (x t : X) : ℕ :=
  ∑ y ∈ columns R t, Fintype.card X ^ 3 / (R x ∩ R y).card

def lightColumn (R : X → Finset X) (t : X) : Finset X :=
  (columns R t).filter fun x => score R x t + Fintype.card X ≤ 6 * Fintype.card X ^ 3

private theorem inter_pos (R : X → Finset X) {x y t : X}
    (hx : x ∈ columns R t) (hy : y ∈ columns R t) : 0 < (R x ∩ R y).card :=
  card_pos.mpr ⟨t, mem_inter.mpr ⟨(mem_columns R).mp hx, (mem_columns R).mp hy⟩⟩

private theorem scaled_load_le (R : X → Finset X) {x t : X} (hx : x ∈ columns R t) :
    (Fintype.card X : ℝ) ^ 3 * ∑ y ∈ columns R t, ((↑(R x ∩ R y).card : ℝ)⁻¹) ≤
      (score R x t : ℝ) + Fintype.card X := by
  simp only [score, Nat.cast_sum, mul_sum]
  calc
    _ ≤ ∑ y ∈ columns R t, ((↑(Fintype.card X ^ 3 / (R x ∩ R y).card : ℕ) : ℝ) + 1) := by
      apply sum_le_sum
      intro y hy
      rw [← Nat.cast_pow]
      exact (floor_div_bounds (inter_pos R hx hy)).2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add_left (by exact_mod_cast card_le_univ (s := columns R t)) _

theorem lightColumn_light (R : X → Finset X) (t : X) : Light R (lightColumn R t) := by
  constructor
  · intro x hx y hy
    exact inter_pos R (mem_filter.mp hx).1 (mem_filter.mp hy).1
  · intro x hx
    have bound : (score R x t : ℝ) + Fintype.card X ≤ 6 * (Fintype.card X : ℝ) ^ 3 := by
      exact_mod_cast (mem_filter.mp hx).2
    have positive : (0 : ℝ) < Fintype.card X := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < Fintype.card X)
    calc
      _ ≤ ∑ y ∈ columns R t, ((↑(R x ∩ R y).card : ℝ)⁻¹) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y _ _ => inv_nonneg.mpr (Nat.cast_nonneg (R x ∩ R y).card))
      _ ≤ 6 := by
        apply le_of_mul_le_mul_left _ (pow_pos positive 3)
        rw [mul_comm _ (6 : ℝ)]
        exact (scaled_load_le R (mem_filter.mp hx).1).trans bound

private theorem sum_columns (R : X → Finset X) (f : X → X → ℕ) :
    ∑ t, ∑ x ∈ columns R t, f x t = ∑ x, ∑ t ∈ R x, f x t := by
  calc
    _ = ∑ t, ∑ x, if t ∈ R x then f x t else 0 := by
      simp only [columns, sum_filter]
    _ = ∑ x, ∑ t, if t ∈ R x then f x t else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      congr 1
      ext t
      simp

-- Across all columns, the contribution of each ordered pair is at most the scale.
private theorem score_budget (R : X → Finset X) :
    ∑ t, ∑ x ∈ columns R t, score R x t ≤ Fintype.card X ^ 3 * Fintype.card X ^ 2 := by
  rw [sum_columns]
  calc
    (∑ x, ∑ t ∈ R x, score R x t) =
        ∑ x, ∑ y, (R x ∩ R y).card * (Fintype.card X ^ 3 / (R x ∩ R y).card) := by
      apply sum_congr rfl
      intro x _
      simp only [score, columns, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      rfl
    _ ≤ ∑ _x : X, ∑ _y : X, Fintype.card X ^ 3 := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact Nat.mul_div_le _ _
    _ = _ := by simp only [sum_const, Nat.nsmul_eq_mul, card_univ]; ring

private theorem column_bound (R : X → Finset X) (t : X) :
    (6 * Fintype.card X ^ 3) * (columns R t).card ≤
      (6 * Fintype.card X ^ 3) * (lightColumn R t).card +
        (∑ x ∈ columns R t, score R x t) + Fintype.card X * (columns R t).card := by
  let scale := 6 * Fintype.card X ^ 3
  change scale * (columns R t).card ≤ scale * (lightColumn R t).card + _ + _
  have good : scale * (lightColumn R t).card =
      ∑ x ∈ columns R t, if score R x t + Fintype.card X ≤ scale then scale else 0 := by
    rw [← sum_filter]
    simp [lightColumn, scale, sum_const, Nat.nsmul_eq_mul, mul_comm]
  rw [good, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ columns R t, scale := by simp [sum_const, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ (∑ x ∈ columns R t,
        (((if score R x t + Fintype.card X ≤ scale then scale else 0) + score R x t) + Fintype.card X)) := by
      apply sum_le_sum
      intro x _
      split_ifs <;> omega
    _ = _ := by rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_comm (Fintype.card X)]

theorem large_column [Nonempty X] (R : X → Finset X)
    (h : Fintype.card X ^ 2 < 3 * ∑ x, (R x).card) :
    ∃ t : X, Fintype.card X ≤ 6 * (lightColumn R t).card := by
  let n := Fintype.card X
  let entries := ∑ t, (columns R t).card
  let good := ∑ t, (lightColumn R t).card
  have hcounts : entries = ∑ x, (R x).card := by
    simpa [entries, sum_const, Nat.nsmul_eq_mul] using sum_columns R (fun _ _ => 1)
  have hdensity : n ^ 2 < 3 * entries := by simpa [n, hcounts] using h
  have hentries : entries ≤ n ^ 2 := by
    calc
      entries ≤ ∑ _t : X, n := sum_le_sum fun t _ => card_le_univ (s := columns R t)
      _ = _ := by simp [sum_const, Nat.nsmul_eq_mul, n, pow_two]
  have hbound := sum_le_sum (fun t (_ : t ∈ (univ : Finset X)) => column_bound R t)
  simp only [sum_add_distrib, ← mul_sum] at hbound
  change 6 * n ^ 3 * entries ≤ 6 * n ^ 3 * good +
    (∑ t, ∑ x ∈ columns R t, score R x t) + n * entries at hbound
  have hscale : n ^ 3 * (2 * n ^ 2 + 2) ≤ n ^ 3 * (6 * good + n ^ 2 + 1) := by
    calc
      _ ≤ n ^ 3 * (6 * entries) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * n ^ 3 * entries := by ring
      _ ≤ 6 * n ^ 3 * good + (∑ t, ∑ x ∈ columns R t, score R x t) + n * entries := hbound
      _ ≤ 6 * n ^ 3 * good + n ^ 3 * n ^ 2 + n * n ^ 2 :=
        Nat.add_le_add (Nat.add_le_add_left (score_budget R) _) (Nat.mul_le_mul_left _ hentries)
      _ = _ := by ring
  have hn : 0 < n := Fintype.card_pos
  have htotal := Nat.le_of_mul_le_mul_left hscale (pow_pos hn 3)
  have hgood : n ^ 2 ≤ 6 * good := by omega
  obtain ⟨t, _, ht⟩ := exists_max_image univ (fun t => (lightColumn R t).card)
    (univ_nonempty : (univ : Finset X).Nonempty)
  have hmax : good ≤ n * (lightColumn R t).card := by
    calc
      _ ≤ ∑ _u : X, (lightColumn R t).card := sum_le_sum fun u _ => ht u (mem_univ _)
      _ = _ := by simp [sum_const, Nat.nsmul_eq_mul, n]
  have hprod : n * n ≤ n * (6 * (lightColumn R t).card) := by
    calc
      _ = n ^ 2 := by ring
      _ ≤ 6 * good := hgood
      _ ≤ 6 * (n * (lightColumn R t).card) := Nat.mul_le_mul_left _ hmax
      _ = _ := by ring
  exact ⟨t, Nat.le_of_mul_le_mul_left hprod hn⟩

end Andreev.ExactRoute

#print axioms Andreev.ExactRoute.lightColumn_light
#print axioms Andreev.ExactRoute.large_column
