import Grid.Uniform
import Grid.EstimatesMaskLoss
/-! Pairwise losses in the first two inclusion-exclusion bounds. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

def wall (n : ι → ℤ) (i : ι) (b : Bool) := if b then n i - 1 else 0
def panel (n : ι → ℤ) (u : ι × Bool) := face0 n u.1 (wall n u.1 u.2)

theorem wall_bounds (hn : ∀ j, 1 ≤ n j) (i : ι) (a : Bool) :
    0 ≤ wall n i a ∧ wall n i a < n i := by
  have := hn i
  unfold wall
  split <;> omega

theorem panel_sub (n : ι → ℤ) (u : ι × Bool) : panel n u ⊆ box n := filter_subset _ _

theorem panel_card (hn : ∀ j, 1 ≤ n j) (u : ι × Bool) :
    (panel n u).card = area n u.1 :=
  face0_card hn (wall_bounds hn _ _).1 (wall_bounds hn _ _).2

theorem perpendicular (hn : ∀ j, 1 ≤ n j) (hi : 1 < n i) (hj : j ≠ i) (a b : Bool) :
    area n i + area (shorten n i) j ≤ (panel n (i,a) ∪ panel n (j,b)).card := by
  let z := if a then (0 : ι → ℤ) else step i
  let s := shift (face0 (shorten n i) j (wall n j b)) z
  have hk := (shorten_mem hn i).mpr hi
  have hp := fun l => (mem_screen.mp hk l).1
  have hs : s.card = area (shorten n i) j := by
    dsimp only [s]; rw [shift_card]
    exact face0_card hp (wall_bounds hn _ _).1 (by
      rw [shorten_ne n hj]; exact (wall_bounds hn _ _).2)
  have he : s ⊆ panel n (j,b) \ panel n (i,a) := by
    intro x hx
    obtain ⟨hb,hw⟩ := mem_filter.mp (mem_shift.mp hx)
    have hm := mem_box.mp hb
    have hz : ∀ k, k ≠ i → z k = 0 := by
      intro k h
      simp only [z]; split
      · rfl
      · simp [step,h]
    have hu := hm i
    rw [Pi.sub_apply,shorten_same] at hu
    apply mem_sdiff.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_box.mpr (fun k => ?_),?_⟩
      · by_cases h : k = i
        · rw [h]; dsimp only [z] at hu
          split at hu <;> simp [step] at hu <;> omega
        · have hv := hm k
          rwa [Pi.sub_apply,hz k h,sub_zero,shorten_ne n h] at hv
      · rwa [Pi.sub_apply,hz j hj,sub_zero] at hw
    · intro hx'
      have h : x i = wall n i a := (mem_filter.mp hx').2
      cases a <;> simp [wall,z,step] at h hu <;> omega
  have h := card_le_card he
  rw [hs] at h
  have hc := card_sdiff_add_card_eq_card
    (show panel n (i,a) ⊆ panel n (i,a) ∪ panel n (j,b) from subset_union_left _ _)
  have eq : (panel n (i,a) ∪ panel n (j,b)) \ panel n (i,a) =
      panel n (j,b) \ panel n (i,a) := by ext; simp; tauto
  rw [eq,panel_card hn] at hc
  change _ + area n i = _ at hc
  omega

theorem panel_pair (hn : ∀ j, 1 ≤ n j) (l : ι) (hl : ∀ j, n j ≤ n l)
    (hN : 2 ≤ (n l).toNat) (u v : ι × Bool) (hne : u ≠ v) :
    exponent (n l).toNat (area n l) ≤ (panel n u ∪ panel n v).card := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  by_cases hi : 1 < n i
  · by_cases hj : j = i
    · subst j
      have dis : Disjoint (panel n (i,a)) (panel n (i,b)) := by
        apply disjoint_left.mpr
        intro x hx hy
        have h : x i = wall n i a := (mem_filter.mp hx).2
        have h' : x i = wall n i b := (mem_filter.mp hy).2
        cases a <;> cases b <;> simp [wall] at h h' hne <;> omega
      rw [card_union_of_disjoint dis,panel_card hn,panel_card hn]
      exact (exponent_range hN).2.trans (by
        dsimp only; rw [two_mul]; exact Nat.add_le_add (area_le hn (hl i)) (area_le hn (hl i)))
    · exact (shorten_loss hn l hl i j).trans (perpendicular hn hi hj a b)
  · have eq : (n i).toNat = 1 := by rw [show n i = 1 by have := hn i; omega]; rfl
    refine le_trans ?_ (card_le_card (subset_union_left (s₁:=panel n (i,a)) (s₂:=panel n (j,b))))
    rw [panel_card hn]
    change _ ≤ area n i
    have e := area_volume n i
    rw [eq,one_mul] at e
    rw [e,← area_volume n l]
    exact (exponent_range hN).2.trans (Nat.mul_le_mul_right _ hN)

end Grid
