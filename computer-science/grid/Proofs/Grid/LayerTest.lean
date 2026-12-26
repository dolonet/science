import Grid.IsolationExamples

/-! Agreement of the two extreme layers is insufficient on an arbitrary
input, even with one additional image on a three-cell row. -/
namespace Grid.Examples
open Finset

def firstBlack : Finset (Finset ℤ) := {{1},{1,3},{1,2},three}
def extraCell : Finset (Finset ℤ) := insert {2,3} firstBlack

theorem firstBlack_valid : Valid three {0} ∅ {1} := by
  refine ⟨by simp,by simp,by simp,?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  decide

theorem firstBlack_eq : firstBlack = table three {0} ∅ {1} := by
  rw [← eval_eq]
  decide

theorem firstBlack_layers (E : Finset ℤ) :
    (Lower firstBlack E ↔ E = {1}) ∧ (Upper three firstBlack E ↔ E = ∅) := by
  rw [firstBlack_eq,theorem1_lower firstBlack_valid,theorem1_upper firstBlack_valid]
  simp [shift]

theorem extraCell_layers (E : Finset ℤ) :
    (Lower extraCell E ↔ E = {1}) ∧ (Upper three extraCell E ↔ E = ∅) := by
  have he : ({2,3} : Finset ℤ).card = 2 := by decide
  have ht : three.card = 3 := by decide
  have lo := (firstBlack_layers {1}).1.mpr rfl
  have hi : three ∈ firstBlack := by decide
  have bound : ∀ D ∈ firstBlack, D.card ≤ 3 := by decide
  constructor
  · constructor
    · rintro ⟨h,hm⟩
      rcases mem_insert.mp h with rfl|h
      · have := hm _ (mem_insert_of_mem lo.1)
        simp [he] at this
      · exact (firstBlack_layers _).1.mp ⟨h,fun D hD => hm D (mem_insert_of_mem hD)⟩
    · rintro rfl
      refine ⟨mem_insert_of_mem lo.1,fun D hD => ?_⟩
      rcases mem_insert.mp hD with rfl|h
      · simp [he]
      · exact lo.2 D h
  · constructor
    · rintro ⟨D,h,e,hm⟩
      rcases mem_insert.mp h with rfl|h
      · have := hm _ (mem_insert_of_mem hi)
        omega
      · exact (firstBlack_layers _).2.mp ⟨D,h,e,fun U hU => hm U (mem_insert_of_mem hU)⟩
    · rintro rfl
      refine ⟨three,mem_insert_of_mem hi,by simp,fun D hD => ?_⟩
      rcases mem_insert.mp hD with rfl|h
      · omega
      · exact ht.symm ▸ bound D h

theorem same_layers :
    IsSearch three firstBlack ∧ Lower firstBlack = Lower extraCell ∧
    Upper three firstBlack = Upper three extraCell ∧ ¬ IsSearch three extraCell := by
  refine ⟨⟨_,_,_,firstBlack_valid,firstBlack_eq⟩,
    funext fun E => propext ((firstBlack_layers E).1.trans (extraCell_layers E).1.symm),
    funext fun E => propext ((firstBlack_layers E).2.trans (extraCell_layers E).2.symm),?_⟩
  rintro ⟨A,B,T,h,e⟩
  have hm : ({2,3} : Finset ℤ) ∈ table three A B T := e ▸ (by decide : ({2,3} : Finset ℤ) ∈ extraCell)
  obtain ⟨_,v,hv,ha,_⟩ := mem_table.mp hm
  have hl := (theorem1_lower h).mpr (mem_image_of_mem (shift A) hv)
  rw [← e,(extraCell_layers _).1] at hl
  rw [hl] at ha
  exact (by decide : ¬ ({1} : Finset ℤ) ⊆ {2,3}) ha

end Grid.Examples
