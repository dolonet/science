import Grid.FixedGreedyEligible
import Grid.GreedyRunCorrect

namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

open Finset
theorem solution_result (full : Bool) :
    ∃ O, ExactCover Ω full b.target O ∧
      (∀ P, ExactCover Ω full b.target P → O.card ≤ P.card) ∧
      (∀ t ∈ solution Z full, t ∈ catalogue Z full) ∧
      (∀ E, E ∈ b.target ↔ ∃ t ∈ solution Z full, E ∈ denotes (rowName b) t) ∧
      (solution Z full).length ≤ 2^volume b.h ∧
      ((solution Z full).length : ℝ) ≤ O.card * (1 + (volume b.h : ℝ) * Real.log 2) := by
  have hn := GreedyRun.cells_nonempty b
  have hu := GreedyRun.positiveRows_subset b
  have hcard := GreedyRun.plan_card b
  rw [GreedyRun.cells_exact] at hn hcard
  rw [GreedyRun.cells_exact,GreedyRun.positiveRows_exact] at hu
  obtain ⟨O,hO,hm⟩ := optimum_exists (b := full) (Grid.axes (Fin b.sides.length)) hn hu
  have hc : catalogue Z full ≠ [] ∨ positives Z = [] := by
    refine or_iff_not_imp_left.mpr ?_
    intro hem
    have hc := not_not.mp hem
    have ht : b.target = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro E hE
      obtain ⟨hsub,hcov⟩ := exactCover_iff.mp hO
      obtain ⟨S,hS,_⟩ := hcov E hE
      have hs := (eligible b S).mpr (hsub hS)
      simp [hc] at hs
    have hlen := image_card (separated b) (positive_inside b) (positive_unique b)
    rw [positives_exact,ht,card_empty] at hlen
    exact List.length_eq_zero.mp hlen.symm
  obtain ⟨_,hcov,hlen,hr⟩ := run_against_tables _ (eligible b) hu hO
  have hmap := selected_eq (separated b) (positive_inside b) (positive_unique b)
    (catalogue_fits b (full := full))
  rw [positives_exact] at hmap
  rw [← hmap] at hcov hlen hr
  rw [List.length_map] at hlen
  rw [List.length_map,hcard] at hr
  refine ⟨O,hO,hm,selected_mem hc,?_,hlen.trans ((card_le_card hu).trans_eq
    (by rw [card_powerset,hcard])),hr⟩
  intro E
  rw [hcov]
  simp only [solution,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hm⟩
    exact ⟨t,ht,hm⟩
  · rintro ⟨t,ht,hm⟩
    exact ⟨_,⟨t,ht,rfl⟩,hm⟩

end Grid.FixedGreedy
