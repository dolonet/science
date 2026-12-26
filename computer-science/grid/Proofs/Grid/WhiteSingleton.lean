import Grid.WhiteBase

namespace Grid.White
open Finset

variable {G : Type} [LinearOrderedAddCommGroup G] {X T : Finset G}

theorem single (ht : T.Nonempty) (hf : (fits X T).card = 1) :
    ∃ B, Valid X ∅ B T ∧ Stable X B T := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hf
  have haFit : shift T a ⊆ X := (fits_iff ht).mp (by simp [ha])
  have singleton_shift (v : G) : shift ({a} : Finset G) v = {v + a} := by
    simp [shift, add_comm a]
  refine ⟨{a}, ⟨by simp, by simp, ht, ?_⟩, ?_⟩
  · intro v hv x hx
    have hx' : x = v + a := by simpa [singleton_shift] using hx
    exact hx'.symm ▸ haFit (shifted hv a)
  · intro E he z hz
    refine mem_table.mpr ⟨hz, ?_⟩
    by_contra hreject
    -- Rejection puts the entire unique translate of T into the shifted support.
    have hcover : shift T a ⊆ shift E z := by
      intro x hx
      by_contra hmiss
      have hv : x - a ∈ T := mem_shift.mp hx
      apply hreject
      refine ⟨x - a, hv, ⟨by simp, ?_⟩⟩
      rw [singleton_shift, sub_add_cancel]
      exact disjoint_left.mpr fun y hy => by
        simpa [mem_singleton.mp hy] using hmiss
    have hsub : shift T (a - z) ⊆ E := by
      simpa [sub_eq_add_neg, add_assoc] using shift_subset hcover (-z)
    have hfit : a - z ∈ fits X T :=
      (fits_iff ht).mpr (hsub.trans (mem_table.mp he).1)
    have hsame : a - z = a := by simpa [ha] using hfit
    have hz0 : z = 0 := by simpa using hsame
    exact hreject (by simpa [hz0] using (mem_table.mp he).2)

end Grid.White
