import Grid.SharpLine

namespace Grid.SharpLine
open Finset

theorem signed_loss {m : ℕ} (hm : 2 ≤ m) : boundary (signed m) = 2*m-2 := by
  have hn : 1 < (signed m).card := by rw [signed_size]; omega
  have hl : BoundaryBound (signed m) (2*m-2) := by
    intro z hz
    have := signed_overlap m z hz
    change 2*m-2 + overlap _ _ ≤ _
    rw [signed_size]
    omega
  apply boundary_unique hn hl
  have h1 : (1:ℤ) ∈ signed m := signed_mem.mpr ⟨0, by omega, Or.inl (by norm_num)⟩
  have h5 : (5:ℤ) ∈ signed m := signed_mem.mpr ⟨1, hm, Or.inl (by norm_num)⟩
  have h2 : 1 < overlap (signed m) 4 := by
    apply one_lt_card.mpr
    exact ⟨5,mem_inter.mpr ⟨h5,mem_shift.mpr (by norm_num; exact h1)⟩,
      -1,mem_inter.mpr ⟨signed_neg h1,mem_shift.mpr (by norm_num; exact signed_neg h5)⟩,
      by norm_num⟩
  refine ⟨4,by norm_num,?_⟩
  have := signed_overlap m 4 (by norm_num)
  rw [signed_size]
  omega

/-- All two-point black supports except possibly antipodal pairs can move. -/
theorem signed_bulk (m : ℕ) :
    (signed m).powersetCard 2 \ (signed m).image (fun x => ({x,-x} : Finset ℤ)) ⊆
      badBlack (signed m) := by
  intro A h
  obtain ⟨ha,ne⟩ := mem_sdiff.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp sz
  have h₁ := sub (mem_insert_self _ _)
  have h₂ := sub (mem_insert_of_mem (mem_singleton_self b))
  have hz : a+b ≠ 0 := by
    intro hz
    exact ne (mem_image.mpr ⟨a,h₁,by rw [show -a = b by omega]⟩)
  have hs : ({a,b} : Finset ℤ) ⊆ signed m ∩ shift (signed m) (a+b) := by
    intro y hy
    refine mem_inter.mpr ⟨sub hy,mem_shift.mpr ?_⟩
    rw [mem_insert,mem_singleton] at hy
    rcases hy with hyt|hyt <;> subst y
    · rw [show a - (a+b) = -b by omega]
      exact signed_neg h₂
    · rw [show b - (a+b) = -a by omega]
      exact signed_neg h₁
  exact mem_badBlack.mpr ⟨a+b,mem_deltas.mpr ⟨hz,a,hs (mem_insert_self ..)⟩,hs⟩

theorem signed_sparse (m : ℕ) :
    badBlack (signed m) ⊆ ((signed m).powersetCard 2 ∪ (signed m).powersetCard 1)
      ∪ (signed m).powersetCard 0 := by
  intro A ha
  have hs := badBlack_subset ha
  obtain ⟨z,hz,hsub⟩ := mem_badBlack.mp ha
  have he := (card_le_card hsub).trans (signed_overlap m z (mem_deltas.mp hz).1)
  simp only [mem_union,mem_powersetCard,hs,true_and]
  omega

end Grid.SharpLine
