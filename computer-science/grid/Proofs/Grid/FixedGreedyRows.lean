import Grid.FixedGreedyShape

/-! Interpretation of indices on a truth tape. Outside the physical
range the label has a default value which no candidate can read. -/
namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

open Finset
noncomputable def rowName (i : ℕ) :=
  if h : i < 2^volume b.h then ((R).row ⟨i,h⟩).val else ∅

theorem rowName_eq (i : Fin (2^volume b.h)) : rowName b i.val = ((R).row i).val := by
  rw [rowName,dif_pos i.isLt]

theorem separated : Separates (rowName b) (2^volume b.h) := by
  intro i j hi hj he
  rw [rowName,dif_pos hi,rowName,dif_pos hj] at he
  exact congrArg Fin.val ((R).row.injective (Subtype.ext he))

theorem input_rows : rangeOf Z = List.range (2^volume b.h) := by
  change List.range b.rows.length = _
  rw [b.full_rows]

theorem input_inside : Inside (rangeOf Z) (2^volume b.h) := by
  rw [input_rows]
  exact fun _ h => List.mem_range.mp h

theorem positive_inside : Inside (positives Z) (2^volume b.h) := inside_filter (input_inside b) _

theorem positive_unique : (positives Z).Nodup := (List.nodup_range _).filter _

theorem images (p : ℕ → Bool) (x : Finset (Fin b.sides.length → ℤ)) :
    x ∈ imageRows (rowName b) ((rangeOf Z).filter p) ↔
      ∃ i : Fin (2^volume b.h), p i.val = true ∧ ((R).row i).val = x := by
  simp only [imageRows,input_rows,mem_image,List.mem_toFinset,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨j,⟨hj,hp⟩,rfl⟩
    exact ⟨⟨j,hj⟩,hp,(rowName_eq b ⟨j,hj⟩).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,⟨i.isLt,hi⟩,rowName_eq b i⟩

theorem positives_exact : imageRows (rowName b) (positives Z) = b.target := by
  ext x
  rw [positives,images,target_rows]
  apply exists_congr
  intro i
  rw [show Z.2.2.1 = b.rows from rfl,FixedCheck.row_eq]

theorem label_exact (w : Slot (volume b.h) → Bool) :
    denotes (rowName b) (label Z (pack w)) = decode b w := by
  ext x
  change x ∈ imageRows (rowName b) ((rangeOf Z).filter
    (FixedCheck.hit (FixedGreedy.insert Z (pack w)) 0)) ↔ _
  rw [images]
  simp only [hit_eqv]
  constructor
  · rintro ⟨i,h,rfl⟩; exact h
  · intro hx
    have hu : x ∈ (Ω).powerset := mem_powerset.mpr (mem_table.mp hx).1
    obtain ⟨i,hi⟩ := (R).row.surjective ⟨x,hu⟩
    exact ⟨i,by rw [hi]; exact hx,congrArg Subtype.val hi⟩

theorem permitted_iff (t : Tag) (ht : Inside t.2 (2^volume b.h)) :
    permitted Z t = true ↔ denotes (rowName b) t ⊆ b.target := by
  rw [permitted,List.all_eq_true,← positives_exact]
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hh := List.mem_toFinset.mp hi
    apply (image_iff (separated b) (positive_inside b) (ht i hh)).mpr
    exact List.mem_filter.mpr ⟨by rw [input_rows]; exact List.mem_range.mpr (ht i hh),h i hh⟩
  · intro h i hi
    have hh := h (mem_image_of_mem (rowName b) (List.mem_toFinset.mpr hi))
    exact (List.mem_filter.mp ((image_iff (separated b) (positive_inside b) (ht i hi)).mp hh)).2

end Grid.FixedGreedy
