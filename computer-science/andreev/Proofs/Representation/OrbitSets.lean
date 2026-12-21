import Turns

namespace Andreev.Routing

open Andreev.Word (turn turn_three)
open Andreev.CubicFiber (tau)
open Finset Polynomial
open scoped Polynomial Classical

variable {K : Type} [Field K] [DecidableEq K]

noncomputable def orb (a : K) (x : Option K) : Finset (Option K) :=
  {x, turn a x, turn a (turn a x)}

noncomputable def touch (c : K) (x : Option K) : Finset (Option K) :=
  orb 1 x ∪ orb c x

theorem orb_self (a : K) (x : Option K) : x ∈ orb a x := by
  simp [orb]

theorem orb_turn {a : K} (ha : a ≠ 0) (x : Option K) :
    orb a (turn a x) = orb a x := by
  ext y
  simp only [orb, turn_three ha, mem_insert, mem_singleton]
  tauto

theorem orb_eq {a : K} (ha : a ≠ 0) (x y : Option K) :
    orb a x = orb a y ↔ x ∈ orb a y := by
  constructor
  · intro h
    rw [← h]
    exact orb_self a x
  · intro h
    simp only [orb, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · rfl
    · exact orb_turn ha y
    · rw [orb_turn ha, orb_turn ha]

private theorem orb_card (a : K) (x : Option K) : (orb a x).card ≤ 3 := by
  exact card_le_three

theorem touch_card (c : K) (x : Option K) : (touch c x).card ≤ 6 := by
  exact (card_union_le _ _).trans (Nat.add_le_add (orb_card 1 x) (orb_card c x))

variable [Fintype K]

private noncomputable def fixed (a : K) : Finset K :=
  univ.filter fun x => tau a x = x

private theorem fixed_card {a : K} (ha : a ≠ 0) : (fixed a).card ≤ 2 := by
  let P : K[X] := X ^ 2 - C a * X + C (a ^ 2)
  have hP : P.natDegree ≤ 2 := by
    have hlin : (C a * (X : K[X])).natDegree ≤ 0 + 1 :=
      natDegree_mul_le_of_le (natDegree_C _).le natDegree_X_le
    rw [show P = _ + C (a ^ 2) from rfl, natDegree_add_C]
    exact (natDegree_sub_le_of_le (le_of_eq (natDegree_X_pow 2)) hlin).trans (by decide)
  have hne : P ≠ 0 := by
    have hcoeff : P.coeff 2 = 1 := by
      simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_self, coeff_X, coeff_C]
      simp
    intro hz
    simp [hz] at hcoeff
  apply le_trans (card_le_degree_of_subset_roots ?_) hP
  intro x hx
  have hfix := (mem_filter.mp (mem_def.mpr hx : x ∈ fixed a)).2
  have hxa : x ≠ a := by
    rintro rfl
    exact ha (by simpa [tau] using hfix.symm)
  have he := (div_eq_iff (sub_ne_zero.mpr hxa.symm)).mp hfix
  apply (mem_roots hne).mpr
  change P.eval x = 0
  simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination he

/-- Exclude the exceptional finite points, infinity, and the two sets of fixed points. -/
theorem good_locations {c : K} (hc : c ≠ 0) :
    ∃ F : Finset (Option K), F.card ≤ 10 ∧ ∀ x, x ∉ F →
      ∃ z : K, x = some z ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ c ∧ tau 1 z ≠ z ∧ tau c z ≠ z := by
  let base : Finset (Option K) := {none, some 0, some 1, some c}
  let exceptional (a : K) := (fixed a).image some
  have hbase : base.card ≤ 4 := card_le_four
  have hfixed {a : K} (ha : a ≠ 0) : (exceptional a).card ≤ 2 :=
    card_image_le.trans (fixed_card ha)
  refine ⟨base ∪ exceptional 1 ∪ exceptional c, ?_, ?_⟩
  · have h₁ : (base ∪ exceptional 1).card ≤ 6 :=
      (card_union_le _ _).trans (Nat.add_le_add hbase (hfixed one_ne_zero))
    exact ((card_union_le _ _).trans (Nat.add_le_add h₁ (hfixed hc))).trans (by decide)
  · intro x hx
    have hbase' : x ∉ base := fun h => hx (mem_union_left _ (mem_union_left _ h))
    cases x with
    | none => exact (hbase' (by simp [base])).elim
    | some z =>
      have hz₀ : z ≠ 0 := fun h => hbase' (by simp [base, h])
      have hz₁ : z ≠ 1 := fun h => hbase' (by simp [base, h])
      have hzc : z ≠ c := fun h => hbase' (by simp [base, h])
      have hexc {a : K} (hf : tau a z = z) : some z ∈ exceptional a :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hf⟩)
      exact ⟨z, rfl, hz₀, hz₁, hzc,
        fun h => hx (mem_union_left _ (mem_union_right _ (hexc h))),
        fun h => hx (mem_union_right _ (hexc h))⟩

end Andreev.Routing

#print axioms Andreev.Routing.orb_self
#print axioms Andreev.Routing.orb_turn
#print axioms Andreev.Routing.orb_eq
#print axioms Andreev.Routing.touch_card
#print axioms Andreev.Routing.good_locations
