import Grid.WhiteBase

namespace Grid.White
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G] {X B C T : Finset G}

private theorem copy_fits (h : Valid X ∅ B T) {S : Finset G} (hS : S ⊆ T)
    {b : G} (hb : b ∈ B) : shift S b ⊆ X := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  simpa [add_comm] using h.white (hS hv) (shifted hb v)

private theorem full_copy_rejected (h : Valid X ∅ B T) (hi : Stable X B T) (c : G) :
    shift T c ∉ table X ∅ B T := by
  intro accepted
  obtain ⟨b, hb⟩ : B.Nonempty := by simpa using h.mask
  have move : shift (shift T c) (b - c) = shift T b := by
    rw [shift_shift, add_comm c, sub_add_cancel]
  have fit : shift (shift T c) (b - c) ⊆ X := move.symm ▸ copy_fits h Subset.rfl hb
  obtain ⟨_, v, hv, _, separated⟩ := mem_table.mp (move ▸ hi _ accepted _ fit)
  exact (disjoint_left.mp separated) (shifted hb v)
    (by simpa [add_comm] using shifted hv b)

private theorem copy_point_covered (h : Valid X ∅ B T) (hi : Stable X B T)
    (hs : Separated B T) (k : Valid X ∅ C T) {c t : G} (hc : c ∈ C) (ht : t ∈ T) :
    ∃ b ∈ B, ∃ u ∈ T, b + u = c + t := by
  obtain ⟨b, hb⟩ : B.Nonempty := by simpa using h.mask
  have eraseDisjoint : Disjoint (shift B t) (shift (T.erase t) b) := by
    refine disjoint_left.mpr ?_
    intro x hxt hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have hvT := mem_of_mem_erase hv
    have hxv : v + b ∈ shift B v := by simpa [add_comm] using shifted hb v
    exact (disjoint_left.mp (hs t ht v hvT (mem_erase.mp hv).1.symm)) hxt hxv
  have accepted : shift (T.erase t) b ∈ table X ∅ B T := by
    exact mem_table.mpr
      ⟨copy_fits h (erase_subset _ _) hb, t, ht, by simp, eraseDisjoint⟩
  have move : shift (shift (T.erase t) b) (c - b) = shift (T.erase t) c := by
    rw [shift_shift, add_comm b, sub_add_cancel]
  have fit : shift (shift (T.erase t) b) (c - b) ⊆ X :=
    move.symm ▸ copy_fits k (erase_subset _ _) hc
  obtain ⟨_, u, hu, _, separated⟩ := mem_table.mp (move ▸ hi _ accepted _ fit)
  have covered : c + t ∈ shift B u := by
    by_contra absent
    apply full_copy_rejected h hi c
    refine mem_table.mpr ⟨copy_fits k Subset.rfl hc, u, hu, by simp, disjoint_left.mpr ?_⟩
    intro x hxu hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    by_cases same : v = t
    · exact absent (by simpa [same, add_comm] using hxu)
    · exact (disjoint_left.mp separated) hxu (shifted (mem_erase.mpr ⟨same, hv⟩) c)
  obtain ⟨a, ha, heq⟩ := mem_image.mp covered
  exact ⟨a, ha, u, hu, heq⟩

private theorem no_first_difference (h : Valid X ∅ B T) (hi : Stable X B T)
    (hs : Separated B T) (k : Valid X ∅ C T) (ks : Separated C T)
    {c : G} (hc : c ∈ C) (hcb : c ∉ B) (earlier : ∀ b ∈ B, b < c → b ∈ C) : False := by
  let t := T.min' h.active
  have ht : t ∈ T := min'_mem _ _
  obtain ⟨b, hb, u, hu, he⟩ := copy_point_covered h hi hs k hc ht
  have htu : t ≤ u := min'_le _ _ hu
  have hbc : b ≤ c := le_of_add_le_add_right (calc
    b + t ≤ b + u := add_le_add_left htu b
    _ = c + t := he)
  have hlt : b < c := lt_of_le_of_ne hbc (fun eq => hcb (eq ▸ hb))
  have distinct : u ≠ t := by
    intro eq
    have same : b + t = c + t := eq ▸ he
    exact hlt.ne (add_right_cancel same)
  exact (disjoint_left.mp (ks u hu t ht distinct)) (shifted (earlier b hb hlt) u)
    (he.symm ▸ shifted hc t)

theorem unique (h : Valid X ∅ B T) (hi : Stable X B T) (hs : Separated B T)
    (k : Valid X ∅ C T) (ki : Stable X C T) (ks : Separated C T) : B = C := by
  by_contra ne
  let difference := (B \ C) ∪ (C \ B)
  have nonempty : difference.Nonempty := by
    by_contra empty
    apply ne
    ext x
    constructor
    · intro hx
      by_contra hx'
      exact empty ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩)⟩
    · intro hx
      by_contra hx'
      exact empty ⟨x, mem_union_right _ (mem_sdiff.mpr ⟨hx, hx'⟩)⟩
  let c := difference.min' nonempty
  have hc : c ∈ difference := min'_mem _ _
  rcases mem_union.mp hc with left | right
  · obtain ⟨hcB, hcC⟩ := mem_sdiff.mp left
    refine no_first_difference k ki ks h hs hcB hcC ?_
    intro a ha halt
    by_contra ha'
    exact (not_le_of_gt halt) (min'_le _ _ (mem_union_right _ (mem_sdiff.mpr ⟨ha, ha'⟩)))
  · obtain ⟨hcC, hcB⟩ := mem_sdiff.mp right
    refine no_first_difference h hi hs k ks hcC hcB ?_
    intro a ha halt
    by_contra ha'
    exact (not_le_of_gt halt) (min'_le _ _ (mem_union_left _ (mem_sdiff.mpr ⟨ha, ha'⟩)))

end Grid.White
