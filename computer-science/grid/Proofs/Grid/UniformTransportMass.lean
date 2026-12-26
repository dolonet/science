import Grid.UniformTransportAxes

/-! Exact transport of the spanning-black correction and the three masses. -/
namespace Grid.UniformTransport
open Finset Estimates
variable {d : ℕ}

private theorem mask_faces {n : Fin d → ℤ} {D : Finset (Fin d → ℤ)} :
    D ∈ masks n ↔ D.Nonempty ∧ D ⊆ box n ∧
      ∀ i, (∃ x ∈ D, x i = 0) ∧ (∃ x ∈ D, x i = n i-1) := by
  constructor
  · intro hm
    obtain ⟨hne,hlo,hhi⟩ := masks_iff.mp hm
    refine ⟨hne,(mem_subsets.mp (mem_filter.mp hm).1).2,fun i => ⟨?_,?_⟩⟩
    · simpa only [hlo,Pi.zero_apply] using (low_spec hne i).1
    · obtain ⟨x,hx,he⟩ := (high_spec hne i).1
      have hh := congrFun hhi i
      change high D i+1 = n i at hh
      exact ⟨x,hx,by omega⟩
  · rintro ⟨hne,hs,h⟩
    refine masks_iff.mpr ⟨hne,funext fun i => ?_,funext fun i => ?_⟩
    · obtain ⟨a,ha,ha0⟩ := (h i).1
      obtain ⟨b,hb,hb0⟩ := (low_spec hne i).1
      have h₀ := (mem_box.mp (hs hb) i).1
      have h₁ := (low_spec hne i).2 a ha
      change low D i = 0
      omega
    · obtain ⟨a,ha,ha0⟩ := (h i).2
      obtain ⟨b,hb,hb0⟩ := (high_spec hne i).1
      have h₀ := (mem_box.mp (hs hb) i).2
      have h₁ := (high_spec hne i).2 a ha
      change high D i+1 = n i
      omega

theorem mask_push (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) (D : Finset (Fin (dim n) → ℤ)) :
    (embedding n).push 0 D ∈ masks n ↔ D ∈ masks (compact n) := by
  let e := embedding n
  rw [mask_faces,mask_faces,← box_push n hn]
  simp only [Embedding.push_nonempty,Embedding.push_subset]
  constructor
  · rintro ⟨hne,hs,hfaces⟩
    refine ⟨hne,hs,fun j => ?_⟩
    have read (a : ℤ)
        (ha : ∃ x ∈ e.push 0 D, x (axisIndex n j) = a) : ∃ z ∈ D, z j = a := by
      obtain ⟨x,hx,hxa⟩ := ha
      obtain ⟨y,hy,rfl⟩ := e.mem_push.mp hx
      change lift n y (axisIndex n j)+0 = a at hxa
      rw [lift_apply,dif_pos (active_side n j),active_roundtrip,add_zero] at hxa
      exact ⟨y,hy,hxa⟩
    exact ⟨read 0 (hfaces _).1,read _ (hfaces _).2⟩
  · rintro ⟨hne,hs,hfaces⟩
    refine ⟨hne,hs,fun i => ?_⟩
    by_cases hi : 1 < n i
    · have emit (a : ℤ) (ha : ∃ z ∈ D, z (active n hi) = a) :
          ∃ x ∈ e.push 0 D, x i = a := by
        obtain ⟨z,hz,hza⟩ := ha
        refine ⟨e.hom z+0,e.mem_push.mpr ⟨z,hz,rfl⟩,?_⟩
        change lift n z i+0 = a
        rwa [lift_apply,dif_pos hi,add_zero]
      exact ⟨emit 0 (hfaces _).1,emit _
        (by simpa only [compact,active_val] using (hfaces (active n hi)).2)⟩
    · obtain ⟨z,hz⟩ := hne
      have hzi : (e.hom z+0) i = 0 := by
        change lift n z i+0 = 0
        rw [lift_apply,dif_neg hi,zero_add]
      have he : n i-1 = 0 := by have := hn i; omega
      exact ⟨⟨_,e.mem_push.mpr ⟨z,hz,rfl⟩,hzi⟩,
        ⟨_,e.mem_push.mpr ⟨z,hz,rfl⟩,hzi.trans he.symm⟩⟩

theorem masks_map (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    masks n = (masks (compact n)).map ((embedding n).supports 0) := by
  let e := embedding n
  ext D
  rw [Finset.mem_map]
  constructor
  · intro hD
    have hs := (mask_faces.mp hD).2.1
    rw [← box_push n hn] at hs
    obtain ⟨U,_,rfl⟩ := e.of_subset hs
    exact ⟨U,(mask_push n hn U).mp hD,rfl⟩
  · rintro ⟨U,hU,rfl⟩
    exact (mask_push n hn U).mpr hU

theorem spanning_eq (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    spanningBlack n = spanningBlack (compact n) := by
  unfold spanningBlack
  rw [masks_map n hn,Finset.sum_map,volume_eq n hn]
  apply Finset.sum_congr rfl
  intro U _
  change 2^(volume (compact n)-((embedding n).push 0 U).card) = _
  rw [Embedding.push_card]

theorem mass_eq (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    (counts n).r = (counts (compact n)).r ∧
    (counts n).g = (counts (compact n)).g ∧ gx n = gx (compact n) := by
  have hr := (embedding n).search_count (offset n) (screen (compact n))
  have hg := (embedding n).good_count (offset n) (screen (compact n))
  rw [screen_push n hn] at hr hg
  exact ⟨by simp only [counts,hr,volume_eq n hn],by simp only [counts,hg,volume_eq n hn],
    by simp only [gx,spanning_eq n hn,volume_eq n hn]⟩

theorem fraction_eq (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    movableFraction n = movableFraction (compact n) ∧
    multipleFraction n = multipleFraction (compact n) ∧
    invariantMovableFraction n = invariantMovableFraction (compact n) ∧
    invariantMultipleFraction n = invariantMultipleFraction (compact n) := by
  have h₀ := (embedding n).samples (offset n) (screen (compact n)) false
  have h₁ := (embedding n).samples (offset n) (screen (compact n)) true
  rw [screen_push n hn] at h₀ h₁
  obtain ⟨h₀n,h₀d,h₀i⟩ := h₀
  obtain ⟨h₁n,h₁d,h₁i⟩ := h₁
  simp only [selection, Bool.false_eq_true,if_false,if_true] at h₀n h₀d h₀i h₁n h₁d h₁i
  simp only [movableFraction,multipleFraction,invariantMovableFraction,invariantMultipleFraction,
    h₀n,h₀d,h₀i,h₁n,h₁d,h₁i,and_self]

end Grid.UniformTransport
