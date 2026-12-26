import Grid.UniformTransportCounts
import Mathlib.Data.Finset.Sort

/-! Drop unit axes. On cells the omitted entries are one, while on
normalized mask offsets they are zero. -/
namespace Grid.UniformTransport
open Finset Estimates
variable {d : ℕ}

def dim (n : Fin d → ℤ) := (nonunit n).card

def axisIndex (n : Fin d → ℤ) : Fin (dim n) ≃ ↥(nonunit n) :=
  (orderIsoOfFin (nonunit n) rfl).toEquiv

def restrict (n : Fin d → ℤ) (x : Fin d → ℤ) : Fin (dim n) → ℤ :=
  fun i => x (axisIndex n i)

def compact (n : Fin d → ℤ) : Fin (dim n) → ℤ := restrict n n

def active (n : Fin d → ℤ) {i : Fin d} (hi : 1 < n i) : Fin (dim n) :=
  (axisIndex n).symm ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

@[simp] theorem active_val (n : Fin d → ℤ) {i : Fin d} (hi : 1 < n i) (x : Fin d → ℤ) :
    restrict n x (active n hi) = x i := by
  unfold restrict active
  rw [Equiv.apply_symm_apply]

theorem active_side (n : Fin d → ℤ) (j : Fin (dim n)) : 1 < n (axisIndex n j) :=
  (mem_filter.mp (axisIndex n j).property).2

def lift (n : Fin d → ℤ) : (Fin (dim n) → ℤ) →+ (Fin d → ℤ) where
  toFun x i := if hi : 1 < n i then x (active n hi) else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : 1 < n i <;> simp [h]

theorem lift_apply (n : Fin d → ℤ) (x : Fin (dim n) → ℤ) (i : Fin d) :
    lift n x i = if hi : 1 < n i then x (active n hi) else 0 := rfl

theorem active_roundtrip (n : Fin d → ℤ) (j : Fin (dim n)) :
    active n (active_side n j) = j := by
  unfold active
  exact Equiv.symm_apply_apply _ j

theorem lift_restrict (n : Fin d → ℤ) (x : Fin (dim n) → ℤ) :
    restrict n (lift n x) = x := by
  funext j
  change lift n x (axisIndex n j) = _
  rw [lift_apply,dif_pos (active_side n j),active_roundtrip]

def embedding (n : Fin d → ℤ) : Embedding (Fin (dim n) → ℤ) (Fin d → ℤ) :=
  ⟨lift n,(fun _ _ h => by simpa only [lift_restrict] using congrArg (restrict n) h)⟩

def offset (n : Fin d → ℤ) (i : Fin d) : ℤ := if 1 < n i then 0 else 1

theorem compact_sides (n : Fin d → ℤ) (i : Fin (dim n)) : 2 ≤ compact n i := by
  have := active_side n i
  exact this

theorem screen_push (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    (embedding n).push (offset n) (screen (compact n)) = screen n := by
  ext x
  rw [(embedding n).mem_push,mem_screen]
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    change 1 ≤ lift n z i + offset n i ∧ lift n z i + offset n i ≤ n i
    by_cases h : 1 < n i
    · simpa only [lift_apply,dif_pos h,offset,if_pos h,add_zero,compact,active_val]
        using (mem_screen.mp hz) (active n h)
    · simp [lift_apply,h,offset,hn]
  · intro hx
    refine ⟨restrict n x,mem_screen.mpr fun j => hx (axisIndex n j),?_⟩
    funext i
    change lift n (restrict n x) i + offset n i = x i
    by_cases h : 1 < n i
    · simp [lift_apply,offset,h]
    · have hxi := hx i
      simp only [lift_apply,dif_neg h,offset,if_neg h,zero_add]
      omega

theorem box_push (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) :
    (embedding n).push 0 (box (compact n)) = box n := by
  ext x
  rw [(embedding n).mem_push,mem_box]
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    change 0 ≤ lift n z i + 0 ∧ lift n z i + 0 < n i
    by_cases h : 1 < n i
    · simpa only [lift_apply,dif_pos h,add_zero,compact,active_val]
        using (mem_box.mp hz) (active n h)
    · simp only [lift_apply,dif_neg h,zero_add,le_refl,true_and]
      exact lt_of_lt_of_le (by decide : (0:ℤ) < 1) (hn i)
  · intro hx
    refine ⟨restrict n x,mem_box.mpr fun j => hx (axisIndex n j),?_⟩
    funext i
    change lift n (restrict n x) i + 0 = x i
    by_cases h : 1 < n i
    · simp [lift_apply,h]
    · have hxi := hx i
      simp only [lift_apply,dif_neg h,add_zero]
      omega

theorem volume_eq (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) : volume n = volume (compact n) := by
  rw [← screen_card,← screen_card,← screen_push n hn,Embedding.push_card]

theorem area_eq (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) {i : Fin d} (hi : 1 < n i) :
    area n i = area (compact n) (active n hi) := by
  have h := volume_eq n hn
  rw [← area_volume n i,← area_volume (compact n) (active n hi),compact,active_val] at h
  exact Nat.eq_of_mul_eq_mul_left (Int.lt_toNat.mpr (by simp; omega)) h

def activeFaceSum (n : Fin d → ℤ) (z : ℚ) := ∑ i ∈ nonunit n, z^area n i

theorem face_sum (n : Fin d → ℤ) (hn : ∀ i, 1 ≤ n i) (z : ℚ) :
    activeFaceSum n z = faceSum (area (compact n)) z := by
  unfold activeFaceSum faceSum
  rw [← sum_attach]
  exact (Fintype.sum_equiv (axisIndex n).symm _ _ (by
    intro i
    have hi : 1 < n i.val := (mem_filter.mp i.property).2
    exact congrArg (fun t => z^t) (area_eq n hn hi)))

end Grid.UniformTransport
