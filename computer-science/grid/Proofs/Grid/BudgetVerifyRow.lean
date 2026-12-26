import Grid.BudgetVerifyFormat
import Grid.BudgetVerifyTransport
import Grid.CookCostComposition

/-! The row coordinates and row-index bit order agree with the actual
printed lower reduction. -/
namespace Grid.BudgetVerify
open Finset Verifier Verifier.Loop
open Complexity (Image)
open Complexity.Row (Point cells idx rowTable support)
open MatchCost

def rowEmbedding : UniformTransport.Embedding Point (Fin 1 → ℤ) where
  hom :=
    { toFun := fun x _ => x ()
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  injective := fun _ _ h => Complexity.Row.point_eq (congrFun h 0)

def rowBox (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n) : Box :=
  ⟨[n],budgetWord k,rows,by simpa using hn,by simpa using ht⟩

@[simp] theorem rowBox_volume (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n) :
    volume (rowBox n k rows hn ht).h = n := by
  rw [Box.volume_eq]
  simp [rowBox]

theorem row_screen (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n) :
    rowEmbedding.push 0 (cells n) = screen (rowBox n k rows hn ht).h := by
  ext x
  rw [rowEmbedding.mem_push,mem_screen]
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hh := (mem_screen.mp hz) ()
    change 1 ≤ z () + 0 ∧ z ()+0 ≤ (n:ℤ)
    exact ⟨by simpa using hh.1,by simpa using hh.2⟩
  · intro hx
    refine ⟨fun _ => x 0,mem_screen.mpr fun _ => ?_,?_⟩
    · exact hx 0
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [rowEmbedding]

theorem target_rows (x : Box) (E : Finset (Fin x.sides.length → ℤ)) :
    E ∈ x.target ↔ ∃ r : Fin (2^volume x.h), x.rowBit r = true ∧
      ((layout x.sides_positive).row r).val = E := by
  rw [Box.target,Verifier.collect_bits]
  constructor
  · rintro ⟨F,hF,rfl⟩
    exact ⟨(layout x.sides_positive).row.symm F,hF,by rw [Equiv.apply_symm_apply]⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(layout x.sides_positive).row r,by
      unfold meaning
      simp only [Function.comp_apply,Equiv.symm_apply_apply,hr],rfl⟩

private theorem row_cell (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n)
    (i : Fin (volume (rowBox n k rows hn ht).h)) :
    (cellMap (rowBox n k rows hn ht).sides_positive i).val = rowEmbedding.hom (idx i.val) := by
  have hi := i.isLt.trans_le (rowBox_volume n k rows hn ht).le
  funext j
  change Fin 1 at j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change ((i.val % n : ℕ) : ℤ)+1 = (i.val:ℤ)+1
  rw [Nat.mod_eq_of_lt hi]

private theorem row_support (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n)
    (r : Fin (2^n)) :
    let b := rowBox n k rows hn ht
    let rr := Fin.cast (congrArg (fun z => 2^z) (rowBox_volume n k rows hn ht).symm) r
    ((layout b.sides_positive).row rr).val =
      rowEmbedding.push 0 (support (Tripartite.inputRow n r)) := by
  intro b rr
  change (rowSupport (cellMap b.sides_positive) rr).val = _
  ext E
  constructor
  · intro hE
    obtain ⟨i,hi,he⟩ := mem_image.mp hE
    have hr := (mem_filter.mp hi).2
    let j := Fin.cast (rowBox_volume n k rows hn ht) i
    refine rowEmbedding.mem_push.mpr ⟨idx j.val,?_,?_⟩
    · exact (Complexity.Row.index_support _ j).mpr hr
    · rw [← he,row_cell n k rows hn ht i,add_zero]
      rfl
  · intro hE
    obtain ⟨U,hU,rfl⟩ := rowEmbedding.mem_push.mp hE
    obtain ⟨j,hj,rfl⟩ := Complexity.Row.mem_support.mp hU
    let i := Fin.cast (rowBox_volume n k rows hn ht).symm j
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,?_⟩
    rw [row_cell n k rows hn ht i,add_zero]
    rfl

theorem row_target (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n)
    (f : Image n → Bool)
    (hr : ∀ r : Fin (2^n), rows.get (Fin.cast ht.symm r) = f (Tripartite.inputRow n r)) :
    (rowBox n k rows hn ht).target =
      rowEmbedding.tables 0 (rowTable (fun y => f y = true)) := by
  let b := rowBox n k rows hn ht
  let castRow : Fin (2^n) ≃ Fin (2^volume b.h) :=
    finCongr (congrArg (fun z => 2^z) (rowBox_volume n k rows hn ht).symm)
  have he (r : Fin (2^n)) : b.rowBit (castRow r) = f (Tripartite.inputRow n r) := hr r
  have hs (r : Fin (2^n)) := row_support n k rows hn ht r
  ext E
  rw [target_rows,rowEmbedding.mem_tables]
  constructor
  · rintro ⟨r,h,rfl⟩
    let j := castRow.symm r
    have h' : castRow j = r := Equiv.apply_symm_apply _ _
    rw [← h',he] at h
    exact ⟨_,Complexity.Row.mem_rowTable.mpr ⟨_,h,rfl⟩,by rw [← h']; exact (hs j).symm⟩
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Complexity.Row.mem_rowTable.mp hU
    obtain ⟨j,rfl⟩ := (Tripartite.inputRow_bijective n).surjective y
    exact ⟨castRow j,(he j).trans hy,hs j⟩

theorem row_dictionary (n k : ℕ) (rows : List Bool) (hn : 0 < n) (ht : rows.length = 2^n)
    (f : Image n → Bool)
    (hr : ∀ r : Fin (2^n), rows.get (Fin.cast ht.symm r) = f (Tripartite.inputRow n r))
    (full : Bool) :
    Certificate.Dictionary (screen (rowBox n k rows hn ht).h) full
      (rowBox n k rows hn ht).target (Pipeline.little (rowBox n k rows hn ht).budget) ↔
      Certificate.Dictionary (cells n) full (rowTable (fun y => f y = true)) k := by
  rw [← row_screen n k rows hn ht,row_target n k rows hn ht f hr]
  change Certificate.Dictionary _ full _ (Pipeline.little (budgetWord k)) ↔ _
  rw [Pipeline.little_budget]
  exact rowEmbedding.dictionary_budget 0 _ _ _ _

end Grid.BudgetVerify
