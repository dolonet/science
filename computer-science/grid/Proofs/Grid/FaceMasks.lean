import Grid.Weights
/-! Transverse face events on normalized supports. -/
namespace Grid
open Finset Estimates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n x : ι → ℤ} {i j : ι} {D : Finset (ι → ℤ)}

theorem mem_box : x ∈ box n ↔ ∀ i, 0 ≤ x i ∧ x i < n i := by
  simp only [box,mem_rect,Pi.sub_apply,Pi.one_apply,Pi.zero_apply]
  exact forall_congr' fun i => by omega

def face0 (n : ι → ℤ) (i : ι) (a : ℤ) := (box n).filter (fun x => x i = a)

theorem face0_card (hn : ∀ i, 1 ≤ n i) {a : ℤ} (ha : 0 ≤ a) (hb : a < n i) :
    (face0 n i a).card = area n i := by
  have he : shift (face0 n i a) 1 = face n i (a+1) := by
    ext x
    simp only [mem_shift,face0,face,mem_filter,mem_box,mem_screen,Pi.sub_apply,Pi.one_apply]
    apply and_congr
    · exact forall_congr' fun j => by omega
    · omega
  rw [← face_card hn (a:=a+1) (by omega) (by omega),← he,shift_card]

theorem face0_sub (n : ι → ℤ) (i : ι) (a : ℤ) : face0 n i a ⊆ box n :=
  filter_subset _ _
