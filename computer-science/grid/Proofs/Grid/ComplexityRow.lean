import Grid.ComplexityScreens
import Grid.ComplexityClasses

/-! # Section 7. Row addresses inside the integer lattice

The single coordinate is indexed by Unit. Cells and starts of the grid
are one-based. Row variables and template offsets are zero-based.
-/
namespace Grid.Complexity.Row
open Finset
abbrev Point := Unit → ℤ

def length (n : ℕ) : Point := fun _ => n
def cells (n : ℕ) := Grid.screen (length n)
def off (j : ℕ) : Point := fun _ => j
def idx (j : ℕ) : Point := fun _ => (j:ℤ)+1

variable {n : ℕ} {u : Point} {E : Finset Point} {x y : Image n} {f : FunctionOn n}

theorem point_eq {v w : Point} (h : v () = w ()) : v = w := by
  funext i
  cases i
  exact h

theorem off_inj : Function.Injective off := fun _ _ h => Int.ofNat_inj.mp (congrFun h ())
theorem idx_inj : Function.Injective idx := by
  intro i j h
  have hh := congrFun h ()
  simp [idx] at hh
  exact hh

@[simp] theorem off_zero : off 0 = 0 := rfl
@[simp] theorem off_idx (j s : ℕ) : off j + idx s = idx (s+j) := by
  apply point_eq
  simp [off,idx]
  omega

@[simp] theorem idx_off (i a : ℕ) : idx i + off a = idx (i+a) := by
  rw [add_comm,off_idx]

theorem off_exists (h : 0 ≤ u ()) : off (u ()).toNat = u :=
  point_eq (Int.toNat_of_nonneg h)

@[simp] theorem idx_mem {j : ℕ} : idx j ∈ cells n ↔ j < n := by
  simp only [cells,mem_screen,length,idx]
  exact ⟨fun h => by have := h (); omega,fun h _ => by omega⟩

theorem cell_index (h : u ∈ cells n) : ∃ i : Fin n, idx i.val = u := by
  have hp := (mem_screen.mp h) ()
  change 1 ≤ u () ∧ u () ≤ (n:ℤ) at hp
  have he : (((u ()-1).toNat:ℕ):ℤ) = u ()-1 := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨(u ()-1).toNat,by omega⟩,point_eq ?_⟩
  change ((u ()-1).toNat : ℤ)+1 = u ()
  omega

theorem cells_nonempty (h : 0 < n) : (cells n).Nonempty :=
  ⟨idx 0,idx_mem.mpr h⟩

theorem cells_card (n : ℕ) : (cells n).card = n := by
  have he : cells n = (range n).image idx := by
    ext v
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := cell_index h
      exact mem_image_of_mem _ (mem_range.mpr i.isLt)
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact idx_mem.mpr (mem_range.mp hi)
  rw [he,card_image_of_injective _ idx_inj,card_range]

def support (x : Image n) : Finset Point :=
  (univ.filter (fun i => x i = true)).image (fun i => idx i.val)

theorem mem_support : u ∈ support x ↔ ∃ i, x i = true ∧ idx i.val = u := by
  simp [support]

@[simp] theorem index_support (x : Image n) (i : Fin n) :
    idx i.val ∈ support x ↔ x i = true := by
  rw [mem_support]
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  rwa [← show j = i from Fin.ext (idx_inj he)]

theorem support_sub (x : Image n) : support x ⊆ cells n := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_support.mp hu
  exact idx_mem.mpr i.isLt

def imageOf (n : ℕ) (E : Finset Point) : Image n :=
  fun i => decide (idx i.val ∈ E)

@[simp] theorem image_support (x : Image n) : imageOf n (support x) = x := by
  funext i
  simp [imageOf]

theorem support_image (h : E ⊆ cells n) : support (imageOf n E) = E := by
  ext u
  by_cases hu : u ∈ cells n
  · obtain ⟨i,rfl⟩ := cell_index hu
    simp [imageOf]
  · exact iff_of_false (fun h => hu (support_sub _ h)) (fun he => hu (h he))

theorem support_inj : Function.Injective (support (n := n)) := by
  intro x y he
  simpa using congrArg (imageOf n) he

@[simp] theorem support_blank (n : ℕ) : support (blank n) = ∅ := by
  simp [support,blank]

noncomputable def rowTable (f : FunctionOn n) : Finset (Finset Point) := by
  classical
  exact (univ.filter f).image support

theorem mem_rowTable : E ∈ rowTable f ↔ ∃ x, f x ∧ support x = E := by
  classical
  simp [rowTable]

@[simp] theorem table_support (f : FunctionOn n) (x : Image n) :
    support x ∈ rowTable f ↔ f x := by
  rw [mem_rowTable]
  exact ⟨fun ⟨_,h,he⟩ => support_inj he ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem rowTable_sub (f : FunctionOn n) : rowTable f ⊆ (cells n).powerset := by
  intro E he
  obtain ⟨x,_,rfl⟩ := mem_rowTable.mp he
  exact mem_powerset.mpr (support_sub x)

theorem rowTable_ext {g : Finset (Finset Point)} (hg : g ⊆ (cells n).powerset) :
    rowTable f = g ↔ ∀ x, f x ↔ support x ∈ g := by
  constructor
  · rintro rfl x
    exact (table_support f x).symm
  · intro h
    ext E
    by_cases he : E ⊆ cells n
    · rw [← support_image he,table_support,h]
    · exact iff_of_false (fun ht => he (mem_powerset.mp (rowTable_sub f ht)))
        (fun ht => he (mem_powerset.mp (hg ht)))

theorem trans_rel :
    Trans x y ↔ ∃ z, shift (support x) z = support y := by
  constructor
  · rintro ⟨a,b,hxy,hyx⟩
    have hh : shift (support x) (off a) = shift (support y) (off b) := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        obtain ⟨i,hi,rfl⟩ := mem_support.mp hu
        obtain ⟨j,hj,he⟩ := hxy i hi
        exact mem_image.mpr ⟨_,(index_support _ _).mpr hj,by simp [he]⟩
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        obtain ⟨j,hj,rfl⟩ := mem_support.mp hu
        obtain ⟨i,hi,he⟩ := hyx j hj
        exact mem_image.mpr ⟨_,(index_support _ _).mpr hi,by simp [he]⟩
    exact ⟨off a-off b,by rw [sub_eq_add_neg,← shift_shift,hh]; simp⟩
  · rintro ⟨z,he⟩
    let a := (z ()).toNat
    let b := (-z ()).toNat
    have ez : z + off b = off a := by
      apply point_eq
      simp only [a,b,off,Pi.add_apply]
      by_cases h : 0 ≤ z ()
      · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega)]
        simp
      · rw [Int.toNat_of_nonpos (by omega : z () ≤ 0), Int.toNat_of_nonneg (by omega)]
        simp
    have hh : shift (support x) (off a) = shift (support y) (off b) := by
      rw [← ez,← shift_shift,he]
    refine ⟨a,b,?_,?_⟩
    · intro i hi
      have hm := shifted ((index_support _ _).mpr hi) (off a)
      rw [hh] at hm
      obtain ⟨v,hv,he⟩ := mem_image.mp hm
      obtain ⟨j,hj,rfl⟩ := mem_support.mp hv
      simp only [idx_off] at he
      exact ⟨j,hj,(idx_inj he).symm⟩
    · intro j hj
      have hm := shifted ((index_support _ _).mpr hj) (off b)
      rw [← hh] at hm
      obtain ⟨v,hv,he⟩ := mem_image.mp hm
      obtain ⟨i,hi,rfl⟩ := mem_support.mp hv
      simp only [idx_off] at he
      exact ⟨i,hi,idx_inj he⟩

theorem figure_equiv (f : FunctionOn n) :
    FigureDict f ↔ Grid.Dictionary (cells n) (rowTable f) := by
  rw [figureDict_iff,dictionary_invariant (fun _ he => mem_powerset.mp (rowTable_sub f he))]
  have he : ∅ ∈ rowTable f ↔ f (blank n) := by simpa using table_support f (blank n)
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨fun h => h0 (he.mp h),?_⟩
    intro E hE z hs
    obtain ⟨x,hx,rfl⟩ := mem_rowTable.mp hE
    exact mem_rowTable.mpr ⟨_,h _ _ (trans_rel.mpr ⟨z,(support_image hs).symm⟩) hx,
      support_image hs⟩
  · rintro ⟨h0,h⟩
    refine ⟨fun h => h0 (he.mpr h),?_⟩
    intro x y ht hx
    obtain ⟨z,hz⟩ := trans_rel.mp ht
    apply (table_support f _).mp
    rw [← hz]
    exact h _ ((table_support _ _).mpr hx) _ (hz.symm ▸ support_sub _)

end Grid.Complexity.Row

