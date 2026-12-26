import Grid.FixedGreedyProgram
import Grid.GreedyCoverMain

/-! Interpretation of table rows, scores and subtraction. Row labels
need only be injective on the actual range of input positions. -/
namespace Grid.FixedGreedy
open Finset GreedyCover
variable {G : Type} [DecidableEq G] {μ : ℕ → G} {N : ℕ}
variable {U : List ℕ} {C : List Tag} {t : Tag}

def Separates (μ : ℕ → G) (N : ℕ) :=
  ∀ i j, i < N → j < N → μ i = μ j → i = j

def Inside (U : List ℕ) (N : ℕ) := ∀ i ∈ U, i < N
def Fits (C : List Tag) (N : ℕ) := ∀ t ∈ C, Inside t.2 N

def imageRows (μ : ℕ → G) (U : List ℕ) := U.toFinset.image μ
def denotes (μ : ℕ → G) (t : Tag) := imageRows μ t.2

theorem image_card (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup) :
    (imageRows μ U).card = U.length := by
  rw [imageRows,card_image_of_injOn,List.toFinset_card_of_nodup hd]
  exact fun i hi j hj => hm i j (hu _ (List.mem_toFinset.mp hi)) (hu _ (List.mem_toFinset.mp hj))

theorem inside_filter (hu : Inside U N) (p : ℕ → Bool) : Inside (U.filter p) N :=
  fun i hi => hu i (List.mem_filter.mp hi).1

theorem covered_eq (i : ℕ) : covered t i = true ↔ i ∈ t.2 := by
  simp [covered,List.any_eq_true]

theorem image_iff (hm : Separates μ N) (hu : Inside U N) {i : ℕ} (hi : i < N) :
    μ i ∈ imageRows μ U ↔ i ∈ U := by
  simp only [imageRows,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [← hm j i (hu j hj) hi h]
  · exact fun h => ⟨i,h,rfl⟩

theorem restrict (μ : ℕ → G) (p : ℕ → Bool) (Q : G → Prop)
    (h : ∀ i ∈ U, p i = true ↔ Q (μ i)) (x : G) :
    x ∈ imageRows μ (U.filter p) ↔ x ∈ imageRows μ U ∧ Q x := by
  simp only [imageRows,mem_image,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hp⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,(h i hi).mp hp⟩
  · rintro ⟨⟨i,hi,rfl⟩,hp⟩
    exact ⟨i,⟨hi,(h i hi).mpr hp⟩,rfl⟩

theorem meet (hm : Separates μ N) (hu : Inside U N) (ht : Inside t.2 N) :
    imageRows μ (U.filter (covered t)) = imageRows μ U ∩ denotes μ t := by
  ext x
  rw [mem_inter]
  exact restrict μ (covered t) (fun y => y ∈ denotes μ t)
    (fun i hi => (covered_eq i).trans (image_iff hm ht (hu i hi)).symm) x

theorem subtract (hm : Separates μ N) (hu : Inside U N) (ht : Inside t.2 N) :
    imageRows μ (U.filter (fun i => !(covered t i))) = imageRows μ U \ denotes μ t := by
  ext x
  rw [mem_sdiff]
  apply restrict μ _ (fun y => y ∉ denotes μ t) _ x
  intro i hi
  simp only [denotes,image_iff hm ht (hu i hi),Bool.not_eq_true,Bool.eq_false_iff,
    covered_eq]
  rw [← covered_eq]
  cases covered t i <;> decide

theorem gain_eq (hm : Separates μ N) (hu : Inside U N) (hd : U.Nodup) (ht : Inside t.2 N) :
    gain U t = score (imageRows μ U) (denotes μ t) := by
  rw [score,← meet hm hu ht]
  exact (image_card hm (inside_filter hu _) (hd.filter _)).symm

end Grid.FixedGreedy
