import Grid.WireTargets
import Grid.BudgetVerifyRow
import Grid.SignedReductions
import Grid.IsolationPatches
import Grid.CircuitTapeDecode

/-! The two representations of a row use Unit and Fin 1 respectively.
An address i names coordinate i+1 in both conventions. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}

abbrev Coord := Fin 1 → ℤ
def side (n : ℕ) : Coord := fun _ => n
def address (i : ℕ) : Coord := fun _ => (i:ℤ)+1

theorem screen_eq (n : ℕ) : rowEmbedding.push 0 (cells n) = screen (side n) := by
  ext x
  rw [rowEmbedding.mem_push,mem_screen]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    have hh := mem_screen.mp hy ()
    change 1 ≤ y () + 0 ∧ y ()+0 ≤ (n:ℤ)
    exact ⟨by simpa using hh.1,by simpa using hh.2⟩
  · intro hx
    refine ⟨fun _ => x 0,mem_screen.mpr fun _ => hx 0,?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [rowEmbedding]

theorem box_eq (h : Point) :
    rowEmbedding.push 0 (box h) = box (rowEmbedding.hom h) := by
  ext x
  rw [rowEmbedding.mem_push,mem_box]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    have hh := mem_box.mp hy ()
    change 0 ≤ y () + 0 ∧ y ()+0 < h ()
    simpa using hh
  · intro hx
    refine ⟨fun _ => x 0,mem_box.mpr fun _ => hx 0,?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [rowEmbedding]

theorem patch_forward {f : Finset (Finset Point)} (h : f ∈ patches (length n)) :
    rowEmbedding.tables 0 f ∈ patches (side n) := by
  obtain ⟨u,hu,A,hA,rfl⟩ := Classes.mem_patches.mp h
  have hn : (box u).Nonempty :=
    ⟨0,mem_box.mpr (fun i => ⟨le_rfl,by have := (mem_screen.mp hu i).1; change 0 < u i; omega⟩)⟩
  refine Classes.mem_patches.mpr ⟨rowEmbedding.hom u,?_,rowEmbedding.push 0 A,?_,?_⟩
  · rw [← screen_eq,rowEmbedding.mem_push]
    exact ⟨u,hu,add_zero _⟩
  · rw [← box_eq,rowEmbedding.push_subset]; exact hA
  · have hs : rowEmbedding.push 0 (box u) \ rowEmbedding.push 0 A =
        rowEmbedding.push 0 (box u \ A) := by
      ext x
      rw [mem_sdiff,rowEmbedding.mem_push,rowEmbedding.mem_push,rowEmbedding.mem_push]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,h⟩
        exact ⟨y,mem_sdiff.mpr ⟨hy,fun hh => h ⟨y,hh,rfl⟩⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        refine ⟨⟨y,(mem_sdiff.mp hy).1,rfl⟩,?_⟩
        rintro ⟨z,hz,he⟩
        have hzy := rowEmbedding.injective (add_right_cancel he)
        exact (mem_sdiff.mp hy).2 (hzy ▸ hz)
    rw [Classes.patch,Classes.patch,← box_eq,← screen_eq,hs,rowEmbedding.fits_push _ _ _ _ hn,
      rowEmbedding.table_push]
    rfl

theorem full_transfer (f : Finset (Finset Point)) :
    rowEmbedding.tables 0 f ∈ fullSearches (screen (side n)) ↔ f ∈ fullSearches (cells n) := by
  rw [← screen_eq]
  have h := rowEmbedding.allowed_image 0 (cells n) true (rowEmbedding.tables 0 f)
  have he : Function.Injective (rowEmbedding.tables 0) := Finset.map_injective _
  simpa only [Certificate.allowed_iff,if_true,he.eq_iff,exists_eq_right] using h

theorem family_transfer {f : Finset (Finset Point)} {P : Prop}
    (h : ∀ a, f ∈ Recognition.family (length n) a ↔ P) (a : Complexity.Mode) :
    rowEmbedding.tables 0 f ∈ Recognition.family (side n) a ↔ P := by
  cases a with
  | R =>
    rw [Recognition.family,← screen_eq,mem_searches,rowEmbedding.push_search,← mem_searches]
    exact h .R
  | S => exact (full_transfer f).trans (h .S)
  | I =>
    refine ⟨fun hp => (h .S).mp ((full_transfer f).mp (Classes.patches_sub _ hp)),?_⟩
    exact fun hp => patch_forward ((h .I).mpr hp)

end Grid.RowTransfer
