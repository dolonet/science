import Grid.FixedGreedyRows

/-! Any subset of the grid has a mask number. In particular one
mask suffices to store the images of one fixed prescribed cell. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

open Finset
noncomputable def point (i : Fin (volume b.h)) := ((layout b.sides_positive).cell i).val
local notation "pt" => point b

theorem mask_exists (S : Finset (Fin b.sides.length → ℤ)) (h : S ⊆ Ω) :
    ∃ a ∈ rangeOf Z, ∀ i : Fin (volume b.h),
      a.testBit i.val = true ↔ ((R).cell i).val ∈ S := by
  obtain ⟨i,hi⟩ := (R).row.surjective ⟨S,mem_powerset.mpr h⟩
  refine ⟨i.val,by rw [input_rows]; exact List.mem_range.mpr i.isLt,fun j => ?_⟩
  have he : (rowSupport (R).cell i).val = S := congrArg Subtype.val hi
  rw [← he,row_mem]

theorem delta_iff (i j k l : Fin (volume b.h)) :
    FixedCheck.delta Z (i.val,j.val) (k.val,l.val) = true ↔
      (pt) i - (pt) j = (pt) k - (pt) l := by
  unfold FixedCheck.delta
  rw [all_fin]
  change (∀ a : Fin b.sides.length, decide
    (axis b.sides i.val a.val + axis b.sides l.val a.val =
     axis b.sides k.val a.val + axis b.sides j.val a.val) = true) ↔ _
  apply Iff.trans _ (show (∀ x, ((pt) i - (pt) j) x = ((pt) k - (pt) l) x) ↔ _ from
    ⟨fun h => funext h, fun h => congrFun h⟩)
  apply forall_congr'
  intro a
  change _ ↔ coords b.h i.val a - coords b.h j.val a =
    coords b.h k.val a - coords b.h l.val a
  simp only [decide_eq_true_eq,Box.h,← axis_value]
  omega

theorem shifts_exist {T : Finset (Fin b.sides.length → ℤ)} (c : Fin (volume b.h))
    (h : ∀ v ∈ T, (pt) c + v ∈ Ω) :
    ∃ u ∈ rangeOf Z, ∀ a d : ℕ, ∀ i j : Fin (volume b.h),
      placed Z ((a,d),(c.val,u)) i.val j.val = true ↔ (pt) i - (pt) j ∈ T := by
  obtain ⟨u,hu,he⟩ := mask_exists b ((Ω).filter fun z => z - (pt) c ∈ T) (filter_subset _ _)
  have he' (k : Fin (volume b.h)) : u.testBit k.val = true ↔ (pt) k - (pt) c ∈ T := by
    rw [he,mem_filter,and_iff_right ((R).cell k).property]; rfl
  refine ⟨u,hu,fun a d i j => ?_⟩
  rw [placed,raw_cells,any_fin]
  change (∃ k : Fin (volume b.h), (u.testBit k.val && FixedCheck.delta Z
    (i.val,j.val) (k.val,c.val)) = true) ↔ _
  simp only [Bool.and_eq_true,he',delta_iff]
  constructor
  · rintro ⟨k,hk,hv⟩; rw [hv]; exact hk
  · intro hm
    obtain ⟨k,hk⟩ := (R).cell.surjective ⟨_,h _ hm⟩
    have hh : (pt) k = (pt) c + ((pt) i - (pt) j) := congrArg Subtype.val hk
    have hu' : (pt) k - (pt) c = (pt) i - (pt) j := by rw [hh]; abel
    exact ⟨k,hu'.symm ▸ hm,hu'.symm⟩

end Grid.FixedGreedy
