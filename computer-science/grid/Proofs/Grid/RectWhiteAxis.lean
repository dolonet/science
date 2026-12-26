import Grid.WhiteBase
import Grid.Boundary

namespace Grid.White
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X B T : Finset G}

/-- The local boundary condition is forced by the largest movable accepted support. -/
theorem boundary_of_stable (h : Valid X ∅ B T) (hi : Stable X B T) {v : G} (hv : v ∈ T) (z : G) :
    ∃ w ∈ T, shift B w ⊆ (X \ shift X z) ∪ shift B (v + z) := by
  let E := (X \ shift B v) ∩ shift X (-z)
  have he : E ∈ table X ∅ B T := mem_table.mpr
    ⟨fun x hx => (mem_sdiff.mp (mem_inter.mp hx).1).1, v, hv, by simp,
     disjoint_left.mpr fun _ hb hx => (mem_sdiff.mp (mem_inter.mp hx).1).2 hb⟩
  have fit : shift E z ⊆ X := shift_subset_iff.mpr (inter_subset_right _ _)
  obtain ⟨_, w, hw, _, hd⟩ := mem_table.mp (hi E he z fit)
  have hwX := h.white hw
  refine ⟨w, hw, fun x hx => ?_⟩
  by_cases hX : x ∈ shift X z
  · have hb : x ∈ shift B (v + z) := by
      by_contra hb
      have hh : x - z ∈ X := mem_shift.mp hX
      have hm : x - z ∉ shift B v := fun h =>
        hb (by rw [← shift_shift]; exact mem_shift.mpr h)
      have hmove : x ∈ shift E z := mem_shift.mpr
        (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hh, hm⟩, by simpa using hwX hx⟩)
      exact disjoint_left.mp hd hx hmove
    exact mem_union_right _ hb
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hwX hx, hX⟩)

section Rectangle

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ι → ℤ} {B T : Finset (ι → ℤ)} {i : ι}

private theorem white_nonempty (h : Valid (screen n) ∅ B T) : B.Nonempty := by
  simpa using h.mask

theorem normalized_white_positions (h : Valid (screen n) ∅ B T) (hnorm : low B = 0) :
    T ⊆ screen (n - high B) := by
  intro v hv
  have fit := (fits_iff (white_nonempty h)).mpr (h.white hv)
  rwa [feasible_rectangle (white_nonempty h), hnorm, sub_zero] at fit

private theorem unit_boundary (x : ι → ℤ) (hx : x ∈ screen n) (i : ι) :
    (x ∈ shift (screen n) (step i) ↔ x i ≠ 1) ∧
    (x ∈ shift (screen n) (-step i) ↔ x i ≠ n i) := by
  have hxi := mem_screen.mp hx i
  constructor
  · rw [mem_shift, mem_screen]
    constructor
    · intro h
      have hl := (h i).1
      simp [step] at hl
      omega
    · intro h j
      by_cases hj : j = i
      · subst j
        simp only [Pi.sub_apply, step, if_pos rfl]
        omega
      · simpa [step, hj] using mem_screen.mp hx j
  · rw [mem_shift, mem_screen]
    constructor
    · intro h
      have hu := (h i).2
      simp [step] at hu
      omega
    · intro h j
      by_cases hj : j = i
      · subst j
        simp only [Pi.sub_apply, Pi.neg_apply, step, if_pos rfl]
        omega
      · simpa [step, hj] using mem_screen.mp hx j

private theorem shift_eq_of_subset {s t : ι → ℤ} (hb : B.Nonempty)
    (h : shift B s ⊆ shift B t) : s = t :=
  (axes ι).free hb (eq_of_subset_of_card_le h (by simp))

/-- A positive move either advances the position or uses a placement on the first face. -/
theorem white_forward (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v : ι → ℤ} (hv : v ∈ T) (i : ι) :
    v + step i ∈ T ∨ ∃ w ∈ T, w i = 1 ∧
      ∀ b ∈ B, 0 < b i → b + w ∈ shift B (v + step i) := by
  obtain ⟨w, hw, hsub⟩ := boundary_of_stable h hi hv (step i)
  have hlo : ∀ b ∈ B, 0 ≤ b i := by
    simpa [hnorm] using (low_spec (white_nonempty h) i).2
  have hwi := (mem_screen.mp (normalized_white_positions h hnorm hw) i).1
  have included (b : ι → ℤ) (hb : b ∈ B) (hgt : 1 < b i + w i) :
      b + w ∈ shift B (v + step i) := by
    have hm := shifted hb w
    rcases mem_union.mp (hsub hm) with hface | hin
    · have hnot := (mem_sdiff.mp hface).2
      apply False.elim
      apply hnot
      exact ((unit_boundary _ (h.white hw hm) i).1).mpr (by simp only [Pi.add_apply]; omega)
    · exact hin
  by_cases he : w i = 1
  · exact Or.inr ⟨w, hw, he, fun b hb hpos => included b hb (by omega)⟩
  · left
    have hinc : shift B w ⊆ shift B (v + step i) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact included b hb (by have := hlo b hb; omega)
    exact shift_eq_of_subset (white_nonempty h) hinc ▸ hw

/-- A negative move either retreats or uses a placement on the last face. -/
theorem white_backward (h : Valid (screen n) ∅ B T) (hnorm : low B = 0)
    (hi : Stable (screen n) B T) {v : ι → ℤ} (hv : v ∈ T) (i : ι) :
    v + (-step i) ∈ T ∨ ∃ w ∈ T, w i = n i - high B i ∧
      ∀ b ∈ B, b i < high B i → b + w ∈ shift B (v + (-step i)) := by
  obtain ⟨w, hw, hsub⟩ := boundary_of_stable h hi hv (-step i)
  have hhi := (high_spec (white_nonempty h) i).2
  have hwi := (mem_screen.mp (normalized_white_positions h hnorm hw) i).2
  simp only [Pi.sub_apply] at hwi
  have included (b : ι → ℤ) (hb : b ∈ B) (hlt : b i + w i < n i) :
      b + w ∈ shift B (v + (-step i)) := by
    have hm := shifted hb w
    rcases mem_union.mp (hsub hm) with hface | hin
    · have hnot := (mem_sdiff.mp hface).2
      apply False.elim
      apply hnot
      exact ((unit_boundary _ (h.white hw hm) i).2).mpr (by simp only [Pi.add_apply]; omega)
    · exact hin
  by_cases he : w i = n i - high B i
  · exact Or.inr ⟨w, hw, he, fun b hb hlt => included b hb (by omega)⟩
  · left
    have hinc : shift B w ⊆ shift B (v + (-step i)) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact included b hb (by have := hhi b hb; omega)
    exact shift_eq_of_subset (white_nonempty h) hinc ▸ hw

end Rectangle
end Grid.White
