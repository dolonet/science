import MeetSpec
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace Andreev.Word
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

private def columns (R : X → Finset X) (t : X) : Finset X :=
  univ.filter fun x => t ∈ R x

private theorem mem_columns (R : X → Finset X) {x t : X} :
    x ∈ columns R t ↔ t ∈ R x := by
  simp [columns]

-- Sum an incidence weight by columns or by rows of the same table.
private theorem sum_columns (R : X → Finset X) (f : X → X → ℝ) :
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

private def reciprocal (R : X → Finset X) (x y : X) : ℝ :=
  (↑(R x ∩ R y).card : ℝ)⁻¹

private theorem reciprocal_nonneg (R : X → Finset X) (x y : X) :
    0 ≤ reciprocal R x y :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

private def load (R : X → Finset X) (x t : X) : ℝ :=
  ∑ y ∈ columns R t, reciprocal R x y

-- A pair of rows contributes at most one unit across all common columns.
private theorem load_budget (R : X → Finset X) :
    ∑ t, ∑ x ∈ columns R t, load R x t ≤ (Fintype.card X : ℝ)^2 := by
  rw [sum_columns]
  calc
    (∑ x, ∑ t ∈ R x, load R x t) =
        ∑ x, ∑ y, (↑(R x ∩ R y).card : ℝ) * reciprocal R x y := by
      apply sum_congr rfl
      intro x _
      simp only [load, columns, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ∑ _x : X, ∑ _y : X, (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases h : (↑(R x ∩ R y).card : ℝ) = 0
      · simp [h]
      · exact le_of_eq (mul_inv_cancel h)
    _ = _ := by simp [sum_const, nsmul_eq_mul, pow_two]

private def lightColumn (R : X → Finset X) (t : X) : Finset X :=
  (columns R t).filter fun x => load R x t ≤ 8

private theorem column_bound (R : X → Finset X) (t : X) :
    ((columns R t).card : ℝ) ≤
      ((lightColumn R t).card : ℝ) + (∑ x ∈ columns R t, load R x t) / 8 := by
  have good :
      ((lightColumn R t).card : ℝ) =
        ∑ x ∈ columns R t, if load R x t ≤ 8 then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [lightColumn, sum_const, nsmul_eq_mul]
  rw [good, sum_div, ← sum_add_distrib]
  calc
    ((columns R t).card : ℝ) = ∑ _x ∈ columns R t, (1 : ℝ) := by
      simp [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have hnonneg : 0 ≤ load R x t := sum_nonneg fun y _ => reciprocal_nonneg R x y
      split_ifs with h
      · linarith
      · linarith

theorem light_set [Nonempty X] (R : X → Finset X)
    (h : Fintype.card X ^ 2 ≤ 4 * ∑ x, (R x).card) :
    ∃ S : Finset X, Fintype.card X ≤ 8 * S.card ∧ Light R S := by
  have hcounts : ∑ t, ((columns R t).card : ℝ) = ∑ x, ((R x).card : ℝ) := by
    simpa [sum_const, nsmul_eq_mul] using sum_columns R (fun _ _ => 1)
  have hdensity : (Fintype.card X : ℝ)^2 ≤ 4 * ∑ x, ((R x).card : ℝ) := by
    exact_mod_cast h
  have hbound := sum_le_sum (fun t (_ : t ∈ (univ : Finset X)) => column_bound R t)
  rw [sum_add_distrib, hcounts] at hbound
  rw [← sum_div] at hbound
  have hsize : (Fintype.card X : ℝ)^2 ≤ 8 * ∑ t, ((lightColumn R t).card : ℝ) := by
    linarith only [hdensity, hbound, load_budget R]
  obtain ⟨t, _, ht⟩ := exists_max_image univ (fun t => (lightColumn R t).card)
    (univ_nonempty : (univ : Finset X).Nonempty)
  have hmax : (∑ u, ((lightColumn R u).card : ℝ)) ≤
      (Fintype.card X : ℝ) * (lightColumn R t).card := by
    calc
      _ ≤ ∑ _u : X, ((lightColumn R t).card : ℝ) := by
        exact sum_le_sum fun u _ => Nat.cast_le.mpr (ht u (mem_univ _))
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hprod : (Fintype.card X : ℝ) * Fintype.card X ≤
      (Fintype.card X : ℝ) * (8 * (lightColumn R t).card) := by
    calc
      _ = (Fintype.card X : ℝ)^2 := (pow_two _).symm
      _ ≤ 8 * ∑ u, ((lightColumn R u).card : ℝ) := hsize
      _ ≤ 8 * ((Fintype.card X : ℝ) * (lightColumn R t).card) := by
        exact mul_le_mul_of_nonneg_left hmax (by norm_num)
      _ = _ := by rw [mul_left_comm]
  refine ⟨lightColumn R t, ?_, ?_⟩
  · exact_mod_cast (le_of_mul_le_mul_left hprod hn)
  · constructor
    · intro x hx y hy
      exact card_pos.mpr ⟨t, mem_inter.mpr
        ⟨(mem_columns R).mp (mem_filter.mp hx).1, (mem_columns R).mp (mem_filter.mp hy).1⟩⟩
    · intro x hx
      calc
        _ ≤ load R x t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y _ _ => reciprocal_nonneg R x y)
        _ ≤ 8 := (mem_filter.mp hx).2

#print axioms light_set

end

end Andreev.Word
