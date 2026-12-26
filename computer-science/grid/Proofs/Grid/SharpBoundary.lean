import Grid.Failure
import Grid.Boundary
import Grid.Estimates

/-! The maximum over all nonzero translations is attained among differences
of cells. This gives a finite expression for b(X) even on irregular windows. -/
namespace Grid
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

def deltas (X : Finset G) := ((X ×ˢ X).image fun p => p.1-p.2).erase 0
def overlap (X : Finset G) (z : G) := (X ∩ shift X z).card
def boundary (X : Finset G) := X.card - (deltas X).sup (overlap X)

theorem attained (hx : 1 < X.card) :
    BoundaryBound X (boundary X) ∧ ∃ v, v ≠ 0 ∧ boundary X + overlap X v = X.card := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hx
  have hn : (deltas X).Nonempty :=
    ⟨x-y,mem_erase.mpr ⟨sub_ne_zero.mpr ne,mem_image.mpr
      ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image (deltas X) (overlap X) hn
  have he : (deltas X).sup (overlap X) = overlap X v :=
    le_antisymm (Finset.sup_le hm) (Finset.le_sup hv)
  have he' : boundary X + overlap X v = X.card := by
    rw [boundary,he,overlap,Nat.sub_add_cancel (card_le_card (inter_subset_left ..))]
  refine ⟨?_,v,(mem_erase.mp hv).1,he'⟩
  intro z hz
  have h : overlap X z ≤ overlap X v := by
    by_cases h : (X ∩ shift X z).Nonempty
    · obtain ⟨u,hu⟩ := h
      obtain ⟨hu,hw⟩ := mem_inter.mp hu
      exact hm _ (mem_erase.mpr ⟨hz,mem_image.mpr ⟨(u,u-z),
        mem_product.mpr ⟨hu,mem_shift.mp hw⟩,sub_sub_cancel u z⟩⟩)
    · rw [overlap,not_nonempty_iff_eq_empty.mp h,card_empty]; exact Nat.zero_le _
  exact (Nat.add_le_add_left h _).trans he'.le

theorem boundary_unique {b : ℕ} (hx : 1 < X.card) (hb : BoundaryBound X b)
    (he : ∃ v, v ≠ 0 ∧ b + overlap X v = X.card) : boundary X = b := by
  obtain ⟨h,z,hz,ez⟩ := attained hx
  obtain ⟨v,hv,ev⟩ := he
  have h₁ := hb z hz
  have h₂ := h v hv
  unfold overlap at ez ev
  omega

theorem movable_probability (o : Anchor G) (hx : 1 < X.card) :
    ((sample X ∩ good X).card : ℚ) / (sample X).card <
      1 / (1 + 2^(boundary X+1)) := by
  have h := theorem8 o hx (attained hx).1
  have hp := Nat.zero_lt_of_lt h
  have hq : (0:ℚ) < (sample X).card := by exact_mod_cast hp
  rw [div_lt_div_iff hq (by positivity),one_mul,mul_comm]
  exact_mod_cast h

theorem boundary_box {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    (hn : ∀ i, 1 ≤ n i) (l : ι) (hl : ∀ i, n i ≤ n l) (hx : 1 < volume n) :
    boundary (screen n) = area n l := by
  obtain ⟨hb,he⟩ := theorem8_boundary hn hl
  have hx' : 1 < (screen n).card := by rwa [screen_card]
  rw [boundary_unique hx' hb he,screen_card,← area_volume n l,
    Nat.mul_div_cancel_left _ (Int.lt_toNat.mpr (by simpa using hn l))]

end Grid
