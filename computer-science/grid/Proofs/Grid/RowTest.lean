import Grid.LayerTest
import Grid.WhiteProbability

/-! The two distinct obstructions in the lower-layer criterion. -/
namespace Grid.Examples
open Finset

theorem missing_box :
    fits three ({1} ∪ {0}) = {1,2} ∧ fits three {1} = {0,1,2} ∧
    ¬ White.Closed three zeroOne := by
  refine ⟨by decide,by decide,?_⟩
  intro h
  have he := h {2} (by decide) (-1) (by decide)
  exact (by decide : shift ({2} : Finset ℤ) (-1) ∉ zeroOne) he

theorem missing_start :
    fits four ({0,2} ∪ {1}) = {1,2} ∧ fits four {0,2} = {1,2} ∧
    Dictionary four patch ∧
    {1,3} ∈ eval four {0,2} {1} {1} ∧ shift ({1,3} : Finset ℤ) 1 = {2,4} ∧
    {2,4} ∉ eval four {0,2} {1} {1} ∧
    ¬ White.Closed four (eval four {0,2} {1} {1}) := by
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide,?_⟩
  · have h : Valid four {0,2} {1} {1,2} := ⟨by decide,by simp,by simp,by decide⟩
    rw [patch,eval_eq,theorem4_simple firstCell h]
    exact ⟨by simp,by decide⟩
  · intro h
    have he := h {1,3} (by decide) 1 (by decide)
    exact (by decide : shift ({1,3} : Finset ℤ) 1 ∉ eval four {0,2} {1} {1}) he

theorem parity (E : Finset ℤ) : E ∈ table six ∅ {0,2,4} {1,2} ↔
    E ⊆ {1,3,5} ∨ E ⊆ {2,4,6} := by
  have ho : six \ shift {0,2,4} (2 : ℤ) = {1,3,5} := by decide
  have he : six \ shift {0,2,4} (1 : ℤ) = {2,4,6} := by decide
  constructor
  · intro hx
    obtain ⟨hs,v,hv,hm⟩ := mem_table.mp hx
    have hu := hm.upper hs
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Or.inr (he ▸ hu)
    · exact Or.inl (ho ▸ hu)
  · rintro (hs|hs)
    · rw [← ho] at hs
      exact mem_table.mpr ⟨hs.trans (sdiff_subset ..),2,by decide,by simp,disjoint_sdiff.mono_right hs⟩
    · rw [← he] at hs
      exact mem_table.mpr ⟨hs.trans (sdiff_subset ..),1,by decide,by simp,disjoint_sdiff.mono_right hs⟩


theorem parity_stable :
    Valid six ∅ {0,2,4} {1,2} ∧ White.Stable six {0,2,4} {1,2} := by
  refine ⟨⟨by simp,by simp,by simp,by decide⟩,?_⟩
  intro E h z hs
  rw [parity] at h ⊢
  have hc : ∃ c : ℤ, ∀ i ∈ E, i%2 = c := by
    rcases h with h|h
    · refine ⟨1,fun i hi => ?_⟩
      have := h hi
      simp only [mem_insert,mem_singleton] at this
      omega
    · refine ⟨0,fun i hi => ?_⟩
      have := h hi
      simp only [mem_insert,mem_singleton] at this
      omega
  obtain ⟨c,hc⟩ := hc
  by_cases hz : (c+z)%2 = 1
  · left
    intro x hx
    have := hs hx
    have hm := hc _ (mem_shift.mp hx)
    simp only [six,mem_insert,mem_singleton] at this ⊢
    omega
  · right
    intro x hx
    have := hs hx
    have hm := hc _ (mem_shift.mp hx)
    simp only [six,mem_insert,mem_singleton] at this ⊢
    omega

theorem endpoints {T : Finset ℤ} (hb : T ⊆ six) (hl : 1 ∈ T) (hu : 6 ∈ T) :
    Valid six ∅ {0} T ∧ White.Stable six {0} T := by
  refine ⟨⟨by simp,by simp,⟨1,hl⟩,?_⟩,?_⟩
  · intro v hv
    simpa [shift] using hb hv
  intro E h z hs
  rcases lt_trichotomy z 0 with hz|hz|hz
  · refine mem_table.mpr ⟨hs,6,hu,by simp,?_⟩
    simp only [shift,image_singleton,zero_add,disjoint_singleton_left]
    intro he
    have hh := (mem_table.mp h).1 (mem_shift.mp he)
    simp only [six,mem_insert,mem_singleton] at hh
    omega
  · rwa [hz,shift_zero]
  · refine mem_table.mpr ⟨hs,1,hl,by simp,?_⟩
    simp only [shift,image_singleton,zero_add,disjoint_singleton_left]
    intro he
    have hh := (mem_table.mp h).1 (mem_shift.mp he)
    simp only [six,mem_insert,mem_singleton] at hh
    omega

end Grid.Examples
