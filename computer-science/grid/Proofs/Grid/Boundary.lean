import Grid.Boxes

/-! Exact boundary loss of a rectangle. -/
namespace Grid
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n z : ι → ℤ} {i j : ι}

def face (n : ι → ℤ) (i : ι) (a : ℤ) := (screen n).filter (fun x => x i = a)
def area (n : ι → ℤ) (i : ι) := ∏ k ∈ univ.erase i, (n k).toNat

theorem area_volume (n : ι → ℤ) (i : ι) :
    (n i).toNat * area n i = volume n := mul_prod_erase _ (fun k => (n k).toNat) (mem_univ i)

theorem face_card (_hn : ∀ i, 1 ≤ n i) {a : ℤ} (ha : 1 ≤ a) (hb : a ≤ n i) :
    (face n i a).card = area n i := by
  let s := fun k => if k = i then ({a} : Finset ℤ) else interval 1 (n k)
  have e : face n i a = Fintype.piFinset s := by
    ext x
    rw [face,mem_filter,mem_screen,Fintype.mem_piFinset]
    constructor
    · rintro ⟨h,hx⟩ k
      by_cases hk : k = i
      · simp [s,hk,hx]
      · simpa [s,hk,mem_interval] using h k
    · intro h
      have eq : x i = a := by simpa [s] using h i
      refine ⟨fun k => ?_,eq⟩
      by_cases hk : k = i
      · rw [hk,eq]; exact ⟨ha,hb⟩
      · simpa [s,hk,mem_interval] using h k
  rw [e,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i)]
  have hi : (s i).card = 1 := by simp [s]
  rw [hi,one_mul]
  exact prod_congr rfl fun k hk => by simp [s,(mem_erase.mp hk).1,card_interval]

theorem area_le (hn : ∀ i, 1 ≤ n i) (hi : n j ≤ n i) : area n i ≤ area n j := by
  have pos : 0 < (n j).toNat := Int.lt_toNat.mpr (by simpa using hn j)
  apply le_of_mul_le_mul_left _ pos
  calc
    (n j).toNat * area n i ≤ (n i).toNat * area n i :=
      Nat.mul_le_mul_right _ (Int.toNat_le_toNat hi)
    _ = (n j).toNat * area n j := (area_volume n i).trans (area_volume n j).symm

theorem boundary_rectangle (hn : ∀ i, 1 ≤ n i) (hi : ∀ j, n j ≤ n i) :
    BoundaryBound (screen n) (area n i) := by
  intro z hz
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    exact hz (funext fun j => by
      by_contra he
      exact h ⟨j,he⟩)
  let a := if 0 < z j then 1 else n j
  have c := face_card hn (i:=j) (a:=a) (by dsimp only [a]; split; exact le_rfl; exact hn j)
    (by dsimp only [a]; split; exact hn j; exact le_rfl)
  have dis : Disjoint (face n j a) (screen n ∩ shift (screen n) z) := by
    apply disjoint_left.mpr
    intro x h hx
    have hl := mem_screen.mp (mem_shift.mp (mem_inter.mp hx).2) j
    have e := (mem_filter.mp h).2
    rw [Pi.sub_apply] at hl
    dsimp only [a] at e
    split at e <;> omega
  have s : face n j a ∪ (screen n ∩ shift (screen n) z) ⊆ screen n :=
    union_subset (filter_subset _ _) (inter_subset_left ..)
  have hc := card_le_card s
  rw [card_union_of_disjoint dis,c] at hc
  exact (Nat.add_le_add_right (area_le hn (hi j)) _).trans hc

def step (i : ι) : ι → ℤ := fun k => if k = i then 1 else 0

theorem unit_overlap (n : ι → ℤ) (i : ι) :
    screen n ∩ shift (screen n) (step i) = screen n \ face n i 1 := by
  ext x
  rw [mem_inter,mem_shift,mem_sdiff,face,mem_filter,and_congr_right_iff]
  intro hx
  have hh := mem_screen.mp hx i
  constructor
  · intro hm h
    have := (mem_screen.mp hm i).1
    simp [step,h.2] at this
  · intro he
    have hn : x i ≠ 1 := fun e => he ⟨hx,e⟩
    refine mem_screen.mpr fun k => ?_
    by_cases hk : k = i
    · simp [hk,step]; omega
    · simpa [step,hk] using mem_screen.mp hx k

theorem theorem8_boundary (hn : ∀ k, 1 ≤ n k) (hi : ∀ j, n j ≤ n i) :
    BoundaryBound (screen n) ((screen n).card / (n i).toNat) ∧
    ∃ z, z ≠ 0 ∧ (screen n).card / (n i).toNat +
      (screen n ∩ shift (screen n) z).card = (screen n).card := by
  have pos : 0 < (n i).toNat := Int.lt_toNat.mpr (by simpa using hn i)
  have e : (screen n).card / (n i).toNat = area n i := by
    rw [screen_card,← area_volume n i,Nat.mul_div_cancel_left _ pos]
  rw [e]
  refine ⟨boundary_rectangle hn hi,step i,?_,?_⟩
  · intro hz
    have := congrFun hz i
    simp [step] at this
  · rw [unit_overlap,← face_card hn le_rfl (hn i),add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)

end Grid

