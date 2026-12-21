import MeetSpec
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Andreev.Word.Rounded

theorem floor_div_bounds {n d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) * (d : ℝ)⁻¹ ∧
    (n : ℝ) * (d : ℝ)⁻¹ ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [← div_eq_mul_inv, le_div_iff hd', div_le_iff hd']
  have he := Nat.mod_add_div n d
  have hm := Nat.mod_lt n hd
  have upper : n ≤ (n / d + 1) * d := by
    have hprod : (n / d + 1) * d = d * (n / d) + d := by ring
    rw [hprod]
    omega
  have lower : (n / d) * d ≤ n := Nat.div_mul_le_self n d
  exact ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩

end Andreev.Word.Rounded

namespace Andreev.Word.Rounded

open scoped BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def columns (R : X → Finset X) (t : X) : Finset X :=
  univ.filter fun x => t ∈ R x

theorem mem_columns (R : X → Finset X) {x t : X} :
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


def score (R : X → Finset X) (x t : X) : ℕ :=
  ∑ y ∈ columns R t, Fintype.card X / (R x ∩ R y).card

private theorem score_bounds (R : X → Finset X) {x t : X} (hx : x ∈ columns R t) :
    ((score R x t : ℕ) : ℝ) ≤ (Fintype.card X : ℝ) * load R x t ∧
    (Fintype.card X : ℝ) * load R x t ≤ ((score R x t : ℕ) : ℝ) + Fintype.card X := by
  have asTerm (y : X) (hy : y ∈ columns R t) :
      (((Fintype.card X / (R x ∩ R y).card : ℕ)) : ℝ) ≤
          (Fintype.card X : ℝ) * reciprocal R x y ∧
      (Fintype.card X : ℝ) * reciprocal R x y ≤
          (((Fintype.card X / (R x ∩ R y).card : ℕ)) : ℝ) + 1 := by
    exact floor_div_bounds (card_pos.mpr
      ⟨t, mem_inter.mpr ⟨(mem_columns R).mp hx, (mem_columns R).mp hy⟩⟩)
  simp only [score, load, Nat.cast_sum, mul_sum]
  refine ⟨sum_le_sum fun y hy => (asTerm y hy).1, ?_⟩
  calc
    _ ≤ ∑ y ∈ columns R t,
        ((((Fintype.card X / (R x ∩ R y).card : ℕ)) : ℝ) + 1) :=
      sum_le_sum fun y hy => (asTerm y hy).2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      have h := card_le_univ (s := columns R t)
      exact add_le_add_left (by exact_mod_cast h) _

private theorem load_of_accepted (R : X → Finset X) {x t : X} (hx : x ∈ columns R t)
    (ht : score R x t ≤ 7 * Fintype.card X) : load R x t ≤ 8 := by
  have hh : ((score R x t : ℕ) : ℝ) ≤ 7 * Fintype.card X := by exact_mod_cast ht
  have h := (score_bounds R hx).2
  have npos : (0 : ℝ) < Fintype.card X := by
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    exact_mod_cast this
  exact le_of_mul_le_mul_left (by linarith) npos

private theorem load_of_rejected (R : X → Finset X) {x t : X} (hx : x ∈ columns R t)
    (ht : ¬ score R x t ≤ 7 * Fintype.card X) : 7 ≤ load R x t := by
  have hh : 7 * (Fintype.card X : ℝ) ≤ (score R x t : ℕ) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ht))
  have h := (score_bounds R hx).1
  have npos : (0 : ℝ) < Fintype.card X := by
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    exact_mod_cast this
  exact le_of_mul_le_mul_left (by linarith) npos

def lightColumn (R : X → Finset X) (t : X) : Finset X :=
  (columns R t).filter fun x => score R x t ≤ 7 * Fintype.card X

private theorem column_bound (R : X → Finset X) (t : X) :
    ((columns R t).card : ℝ) ≤
      ((lightColumn R t).card : ℝ) + (∑ x ∈ columns R t, load R x t) / 7 := by
  have good :
      ((lightColumn R t).card : ℝ) =
        ∑ x ∈ columns R t, if score R x t ≤ 7 * Fintype.card X then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [lightColumn, sum_const, nsmul_eq_mul]
  rw [good, sum_div, ← sum_add_distrib]
  calc
    ((columns R t).card : ℝ) = ∑ _x ∈ columns R t, (1 : ℝ) := by
      simp [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x ht
      have hnonneg : 0 ≤ load R x t := sum_nonneg fun y _ => reciprocal_nonneg R x y
      split_ifs with h
      · linarith
      · have hb := load_of_rejected R ht h
        linarith

theorem lightColumn_light (R : X → Finset X) (t : X) : Light R (lightColumn R t) := by
  constructor
  · intro x hx y hy
    exact card_pos.mpr ⟨t, mem_inter.mpr
      ⟨(mem_columns R).mp (mem_filter.mp hx).1, (mem_columns R).mp (mem_filter.mp hy).1⟩⟩
  · intro x hx
    calc
      _ ≤ load R x t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun y _ _ => reciprocal_nonneg R x y)
      _ ≤ 8 := load_of_accepted R (mem_filter.mp hx).1 (mem_filter.mp hx).2


theorem rounded_light_column [Nonempty X] (R : X → Finset X)
    (h : 2 * Fintype.card X ^ 2 ≤ 7 * ∑ x, (R x).card) :
    ∃ t : X, Fintype.card X ≤ 8 * (lightColumn R t).card := by
  have hcounts : ∑ t, ((columns R t).card : ℝ) = ∑ x, ((R x).card : ℝ) := by
    simpa [sum_const, nsmul_eq_mul] using sum_columns R (fun _ _ => 1)
  have hdensity : 2 * (Fintype.card X : ℝ)^2 ≤ 7 * ∑ x, ((R x).card : ℝ) := by
    exact_mod_cast h
  have hbound := sum_le_sum (fun t (_ : t ∈ (univ : Finset X)) => column_bound R t)
  rw [sum_add_distrib, hcounts] at hbound
  rw [← sum_div] at hbound
  have hsize : (Fintype.card X : ℝ)^2 ≤ 7 * ∑ t, ((lightColumn R t).card : ℝ) := by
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
      (Fintype.card X : ℝ) * (7 * (lightColumn R t).card) := by
    calc
      _ = (Fintype.card X : ℝ)^2 := (pow_two _).symm
      _ ≤ 7 * ∑ u, ((lightColumn R u).card : ℝ) := hsize
      _ ≤ 7 * ((Fintype.card X : ℝ) * (lightColumn R t).card) := by
        exact mul_le_mul_of_nonneg_left hmax (by norm_num)
      _ = _ := by rw [mul_left_comm]
  refine ⟨t, ?_⟩
  have hm : Fintype.card X ≤ 7 * (lightColumn R t).card := by
    exact_mod_cast (le_of_mul_le_mul_left hprod hn)
  omega



end

#print axioms floor_div_bounds
#print axioms columns
#print axioms mem_columns
#print axioms score
#print axioms lightColumn
#print axioms lightColumn_light
#print axioms rounded_light_column

end Andreev.Word.Rounded
