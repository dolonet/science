import Grid.RectWhitePacking
import Grid.IsolationLong

/-! Specializations of the divisor sum to rows and binary cubes.
Axes omitted from the projected screen have length one. -/
namespace Grid.White
open Finset
variable {d : ℕ}

def padded (n : Fin d → ℤ) (J : Finset (Fin d)) : Fin d → ℤ :=
  fun i => if i ∈ J then n i else 1

theorem face_padding (n : Fin d → ℤ) (J : Finset (Fin d)) :
    H 2 (selectedLengths n (fun i => i ∈ J)) = H 2 (padded n J) := by
  classical
  rw [← card_faceCovers,← card_faceCovers]
  let P := fun i => i ∈ J
  let m := selectedLengths n P
  let f := selectedProject P
  let g := fun (x : Subtype P → ℤ) (i : Fin d) => if h : i ∈ J then x ⟨i,h⟩ else 1
  have fg (x : Subtype P → ℤ) : f (g x) = x := by
    funext j
    simp [f,g,selectedProject,show j.val ∈ J from j.property]
  have gf {x} (hx : x ∈ screen (padded n J)) : g (f x) = x := by
    funext i
    by_cases h : i ∈ J
    · simp [g,f,selectedProject,h]
    · have h' := mem_screen.mp hx i
      simp only [padded,if_neg h] at h'
      simp only [g,dif_neg h]
      omega
  have forward {x} (hx : x ∈ screen m) : g x ∈ screen (padded n J) := by
    apply mem_screen.mpr
    intro i
    by_cases h : i ∈ J
    · simpa only [m,g,padded,if_pos h,dif_pos h,selectedLengths] using
        mem_screen.mp hx (⟨i,h⟩ : Subtype P)
    · simp [g,padded,h]
  have backward {x} (hx : x ∈ screen (padded n J)) : f x ∈ screen m := by
    apply mem_screen.mpr
    intro i
    simpa only [f,selectedProject,m,selectedLengths,padded,if_pos (show i.val ∈ J from i.property)]
      using mem_screen.mp hx i.val
  apply card_bij (fun S _ => S.image g)
  · intro S h
    obtain ⟨hne,hs,hh⟩ := mem_faceCovers.mp h
    refine mem_faceCovers.mpr ⟨hne.image _,?_,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact forward (hs hx)
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨⟨x,hx,he⟩,⟨y,hy,he'⟩⟩ := hh ⟨i,hi⟩
      exact ⟨⟨_,mem_image_of_mem g hx, by simpa only [g,dif_pos hi] using he⟩,
        ⟨_,mem_image_of_mem g hy, by simpa only [g,dif_pos hi,padded,if_pos hi,selectedLengths] using he'⟩⟩
    · obtain ⟨x,hx⟩ := hne
      exact ⟨⟨_,mem_image_of_mem g hx,by simp [g,hi]⟩,
        ⟨_,mem_image_of_mem g hx,by simp [g,padded,hi]⟩⟩
  · intro S _ T _ he
    have H := congrArg (Finset.image f) he
    simpa [image_image,Function.comp_def,fg] using H
  · intro T h
    obtain ⟨hne,hs,hh⟩ := mem_faceCovers.mp h
    refine ⟨T.image f,mem_faceCovers.mpr ⟨hne.image _,?_,?_⟩,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact backward (hs hx)
    · intro i
      obtain ⟨⟨x,hx,he⟩,⟨y,hy,he'⟩⟩ := hh i.val
      exact ⟨⟨_,mem_image_of_mem f hx,he⟩,⟨_,mem_image_of_mem f hy,by
        simpa only [padded,if_pos (show i.val ∈ J from i.property)] using he'⟩⟩
    · rw [image_image]
      exact (image_congr (g := id) (fun _ hx => gf (hs hx))).trans image_id

end Grid.White
