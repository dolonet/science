import Grid.Dual

namespace Grid.White
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

/-- A shape of positive size has two fitting positions exactly when some
nonzero displacement leaves enough room in the overlap. -/
theorem threshold (o : Anchor G) (w : ℕ) (hw : 0 < w) :
    (∀ T ∈ shapes o X, T.card = w → (fits X T).card = 1) ↔
      ∀ z : G, z ≠ 0 → (X ∩ shift X z).card < w := by
  constructor
  · intro single z hz
    by_contra large
    obtain ⟨S, hS, hcard⟩ := le_card_iff_exists_subset_card.mp (le_of_not_gt large)
    have hne : S.Nonempty := card_pos.mp (hcard ▸ hw)
    have hX : S ⊆ X := hS.trans (inter_subset_left _ _)
    have hzX : S ⊆ shift X z := hS.trans (inter_subset_right _ _)
    have hnorm : o.norm S ∈ shapes o X :=
      mem_image.mpr ⟨S, mem_subsets.mpr ⟨hne, hX⟩, rfl⟩
    have hcount : (fits X S).card = 1 := by
      simpa [Anchor.norm, fits_shift hne] using single _ hnorm (by simpa [Anchor.norm] using hcard)
    have h0 : (0 : G) ∈ fits X S := (fits_iff hne).mpr (by simpa using hX)
    have hneg : -z ∈ fits X S :=
      (fits_iff hne).mpr (shift_subset_iff.mpr (by simpa using hzX))
    obtain ⟨v, hsingle⟩ := card_eq_one.mp hcount
    have e0 : (0 : G) = v := mem_singleton.mp (hsingle ▸ h0)
    have eneg : -z = v := mem_singleton.mp (hsingle ▸ hneg)
    exact hz (neg_eq_zero.mp (eneg.trans e0.symm))
  · intro small T hT hcard
    obtain ⟨hne, _, v, hv⟩ := mem_shapes.mp hT
    refine card_eq_one.mpr ⟨v, eq_singleton_iff_unique_mem.mpr ⟨hv, ?_⟩⟩
    intro u hu
    by_contra huv
    have placed := (fits_iff hne).mp hu
    have moved := shift_subset ((fits_iff hne).mp hv) (u - v)
    rw [shift_shift, add_comm v, sub_add_cancel] at moved
    have included : shift T u ⊆ X ∩ shift X (u - v) := by
      intro x hx
      exact mem_inter.mpr ⟨placed hx, moved hx⟩
    have enough : w ≤ (X ∩ shift X (u - v)).card := by
      simpa [hcard] using card_le_card included
    exact (not_le_of_gt (small (u - v) (sub_ne_zero.mpr huv))) enough

end Grid.White
