import Grid.BookTapeQuery
import Grid.CircuitRunRipple

/-! A signed row term uses zero-based literal addresses. The directory
uses one-based coordinates, but its references are still zero-based.
The two sign fields preserve the order within each sign. -/
namespace Grid.RowBridge
open Grid.Complexity.Stream

def points (n : ℕ) (i : Fin n) : Grid.ScanDigits.Point 1 :=
  fun _ => (i.val : ℤ)+1

def side (n : ℕ) (pos : Bool) (t : RawTerm) : List (Fin n) :=
  t.filterMap (fun x =>
    if h : x.1 = pos ∧ x.2 < n then some ⟨x.2,h.2⟩ else none)

def row (n : ℕ) (t : RawTerm) : Grid.BookTape.RawRow n :=
  (side n true t, side n false t)

def rows (n : ℕ) (xs : List Record) : List (Grid.BookTape.RawRow n) :=
  (xs.bind rawRecord).map (row n)

def rowAsCube {n : ℕ} (a : Grid.BookTape.RawRow n) : Grid.Complexity.Row.Cube :=
  ⟨(a.1.map (fun j => Grid.Complexity.Row.idx j.val)).toFinset,
   (a.2.map (fun j => Grid.Complexity.Row.idx j.val)).toFinset⟩

theorem mem_side {n : ℕ} {pos : Bool} {t : RawTerm} {j : Fin n} :
    j ∈ side n pos t ↔ (pos,j.val) ∈ t := by
  unfold side
  rw [List.mem_filterMap]
  constructor
  · intro ⟨⟨b,i⟩,hi,he⟩
    split at he
    · rename_i h
      obtain ⟨rfl,_⟩ := h
      have hv := congrArg Fin.val (Option.some.inj he)
      change i = j.val at hv
      rw [← hv]
      exact hi
    · cases he
  · intro h
    exact ⟨(pos,j.val),h,by rw [dif_pos ⟨rfl,j.isLt⟩]⟩

theorem rowAsCube_row {n : ℕ} (t : RawTerm) (h : ∀ a ∈ t, a.2 < n) :
    rowAsCube (row n t) = t.cube := by
  have H (pos : Bool) (x : Grid.Complexity.Row.Point) :
      x ∈ ((side n pos t).map (fun j => Grid.Complexity.Row.idx j.val)).toFinset ↔
        ∃ a : Bool × ℕ, a ∈ t ∧ a.1 = pos ∧ Grid.Complexity.Row.idx a.2 = x := by
    simp only [List.mem_toFinset, List.mem_map, mem_side]
    constructor
    · intro ⟨j,hj,hx⟩
      exact ⟨(pos,j.val),hj,rfl,hx⟩
    · rintro ⟨⟨b,i⟩,ha,rfl,he⟩
      exact ⟨⟨i,h _ ha⟩,ha,he⟩
  apply Grid.Isolation.Term.ext <;> ext x
  · change x ∈ ((side n true t).map (fun j => Grid.Complexity.Row.idx j.val)).toFinset ↔ _
    rw [H]
    simp [RawTerm.cube, List.mem_filter, and_assoc]
  · change x ∈ ((side n false t).map (fun j => Grid.Complexity.Row.idx j.val)).toFinset ↔ _
    rw [H]
    simp [RawTerm.cube, List.mem_filter, and_assoc]

theorem rowsAsCubes (n : ℕ) (xs : List Record)
    (h : ∀ t ∈ xs.bind rawRecord, ∀ a ∈ t, a.2 < n) :
    (rows n xs).map rowAsCube = Grid.Complexity.Stream.tape xs := by
  rw [← records_cube, rows, List.map_map]
  apply List.map_congr
  intro t ht
  exact rowAsCube_row t (h _ ht)

end Grid.RowBridge
