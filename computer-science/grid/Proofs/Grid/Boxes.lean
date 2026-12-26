import Grid.Movable
import Mathlib.Data.Fintype.Pi

/-! Rectangle geometry. A length vector is indexed by any finite axis type.
The one-based screen is also the set of possible vectors of side lengths. -/
namespace Grid
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B D T : Finset (ι → ℤ)} {n v l u h : ι → ℤ}

def interval (a b : ℤ) := (range (b-a+1).toNat).image (fun j : ℕ => a + (j:ℤ))

theorem mem_interval {x a b : ℤ} : x ∈ interval a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [interval,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; rw [Int.lt_toNat] at hj; omega
  · rintro ⟨ha,hb⟩
    refine ⟨(x-a).toNat,?_,?_⟩
    · rw [Int.lt_toNat,Int.toNat_of_nonneg (by omega)]; omega
    · rw [Int.toNat_of_nonneg (by omega)]; omega

theorem card_interval (a b : ℤ) : (interval a b).card = (b-a+1).toNat := by
  unfold interval
  rw [card_image_of_injective,card_range]
  intro i j e
  exact Int.ofNat_inj.mp (add_left_cancel e)

def rect (l u : ι → ℤ) : Finset (ι → ℤ) := Fintype.piFinset (fun i => interval (l i) (u i))

theorem mem_rect : v ∈ rect l u ↔ ∀ i, l i ≤ v i ∧ v i ≤ u i := by
  simp only [rect,Fintype.mem_piFinset,mem_interval]

theorem rect_card (l u : ι → ℤ) :
    (rect l u).card = ∏ i, (u i - l i + 1).toNat := by
  simp only [rect,Fintype.card_piFinset,card_interval]

theorem rect_ends (hh : (rect l u).Nonempty) : l ∈ rect l u ∧ u ∈ rect l u := by
  obtain ⟨x,hx⟩ := hh
  have h := mem_rect.mp hx
  exact ⟨mem_rect.mpr fun i => ⟨le_rfl,(h i).1.trans (h i).2⟩,
         mem_rect.mpr fun i => ⟨(h i).1.trans (h i).2,le_rfl⟩⟩

def screen (n : ι → ℤ) := rect 1 n
def volume (n : ι → ℤ) : ℕ := ∏ i, (n i).toNat

theorem mem_screen : v ∈ screen n ↔ ∀ i, 1 ≤ v i ∧ v i ≤ n i := mem_rect

theorem screen_card (n : ι → ℤ) : (screen n).card = volume n := by
  simp [screen,rect_card,volume]

def high (D : Finset (ι → ℤ)) (i : ι) : ℤ :=
  if h : (D.image (fun u => u i)).Nonempty then (D.image (fun u => u i)).max' h else 0

theorem high_spec (hd : D.Nonempty) (i : ι) :
    (∃ x ∈ D, x i = high D i) ∧ (∀ x ∈ D, x i ≤ high D i) := by
  have hh : (D.image (fun u => u i)).Nonempty := hd.image _
  unfold high
  rw [dif_pos hh]
  exact ⟨mem_image.mp (max'_mem _ _),fun x hx => le_max' _ _ (mem_image_of_mem (fun u => u i) hx)⟩

def hull (D : Finset (ι → ℤ)) := rect (low D) (high D)

theorem subset_hull (hd : D.Nonempty) : D ⊆ hull D :=
  fun x hx => mem_rect.mpr fun i => ⟨(low_spec hd i).2 x hx,(high_spec hd i).2 x hx⟩

theorem feasible_rectangle (hd : D.Nonempty) :
    fits (screen n) D = rect (1 - low D) (n - high D) := by
  ext v
  rw [fits_iff hd,mem_rect]
  simp only [Pi.sub_apply,Pi.one_apply]
  constructor
  · intro hs i
    obtain ⟨a,ha,ea⟩ := (low_spec hd i).1
    obtain ⟨b,hb,eb⟩ := (high_spec hd i).1
    have l := (mem_screen.mp (hs (shifted ha v)) i).1
    have r := (mem_screen.mp (hs (shifted hb v)) i).2
    simp only [Pi.add_apply, ea,eb] at l r
    omega
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    apply mem_screen.mpr
    intro i
    have lo := (low_spec hd i).2 a ha
    have hi := (high_spec hd i).2 a ha
    have := h i
    simp only [Pi.add_apply]
    omega

theorem double_fits (hd : D.Nonempty) (hf : (fits (screen n) D).Nonempty) :
    fits (screen n) (fits (screen n) D) = hull D := by
  ext x
  rw [fits_iff hf]
  rw [feasible_rectangle hd] at hf ⊢
  obtain ⟨hl,hr⟩ := rect_ends hf
  constructor
  · intro hs
    apply mem_rect.mpr
    intro i
    have l := (mem_screen.mp (hs (shifted hl x)) i).1
    have r := (mem_screen.mp (hs (shifted hr x)) i).2
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply] at l r
    omega
  · intro hx a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    apply mem_screen.mpr
    intro i
    have h := mem_rect.mp hv i
    have e := mem_rect.mp hx i
    simp only [Pi.sub_apply,Pi.one_apply] at h
    simp only [Pi.add_apply]
    omega

theorem triple_fits {G : Type} [AddCommGroup G] [DecidableEq G] {U X : Finset G}
    (hu : U.Nonempty) (hf : (fits X U).Nonempty) :
    fits X (fits X (fits X U)) = fits X U := by
  have s := (dual_subset hf hu).mp (Subset.rfl : fits X U ⊆ fits X U)
  have he := hu.mono s
  apply Subset.antisymm
  · intro v hv
    exact (fits_iff hu).mpr ((shift_subset s v).trans ((fits_iff he).mp hv))
  · exact (dual_subset hf he).mpr Subset.rfl

theorem theorem4_rectangle (h : Valid (screen n) A B T) :
    Dictionary (screen n) (table (screen n) A B T) ↔
      A.Nonempty ∧ T = fits (screen n) (A ∪ B) ∧ hull A = hull (A ∪ B) := by
  rw [theorem4 (axes ι) h]
  have hd := h.active.mono h.allowed
  constructor
  · rintro ⟨ha,et,eq⟩
    exact ⟨ha,et,by rw [← double_fits h.mask hd,eq,double_fits ha (eq ▸ hd)]⟩
  · rintro ⟨ha,et,eq⟩
    have hf := hd.mono (h.fitsBlack ha)
    rw [← double_fits h.mask hd,← double_fits ha hf] at eq
    exact ⟨ha,et,by rw [← triple_fits h.mask hd,← eq,triple_fits ha hf]⟩

def box (h : ι → ℤ) := rect 0 (h-1)
def sides (D : Finset (ι → ℤ)) := high D + 1
def places (n h : ι → ℤ) := volume (n - h + 1)

theorem box_card (h : ι → ℤ) : (box h).card = volume h := by
  simp [box,rect_card,volume]

theorem shape_bounds (hd : D ∈ shapes (axes ι) (screen n)) : sides D ∈ screen n := by
  obtain ⟨hne,hl,hf⟩ := mem_shapes.mp hd
  change low D = 0 at hl
  obtain ⟨x,hx⟩ := (mem_shapes.mp hd).1
  rw [feasible_rectangle hne,hl,sub_zero] at hf
  apply mem_screen.mpr
  intro i
  have l := (low_spec hne i).2 x hx
  have u := (high_spec hne i).2 x hx
  have v := (mem_rect.mp (rect_ends hf).1 i).2
  rw [hl] at l
  simp only [Pi.zero_apply, Pi.one_apply,Pi.sub_apply] at l v
  simp only [sides, Pi.add_apply,Pi.one_apply]
  omega

theorem shape_fits (hd : D ∈ shapes (axes ι) (screen n)) :
    fits (screen n) D = screen (n - sides D + 1) := by
  obtain ⟨hne,hl,_⟩ := mem_shapes.mp hd
  change low D = 0 at hl
  rw [feasible_rectangle hne,hl,sub_zero,sides,sub_add_eq_sub_sub,sub_add_cancel]
  rfl

theorem shape_hull (hd : D ∈ shapes (axes ι) (screen n)) :
    hull D = box (sides D) := by
  have hl : low D = 0 := (mem_shapes.mp hd).2.1
  rw [hull,hl,box,sides,add_sub_cancel_right]

end Grid

