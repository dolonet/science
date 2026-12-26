import Grid.GreedySerialOperations
import Grid.BudgetVerifyComplete
import Grid.IsolationVectors

/-! The rectangular input uses the verifier's least-significant-axis
cell order and its truth-row order. The lexicographic comparison is a
finite decidable computation on the coordinates. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop BudgetVerify MatchCost GreedyCover

private def vectorLT {d : ℕ} (a b : Fin d → ℤ) : Prop :=
  Pi.Lex (· < ·) (fun {_} => (· < ·)) a b

private def vectorDec {d : ℕ} (a b : Fin d → ℤ) : Decidable (vectorLT a b) :=
  inferInstanceAs (Decidable (∃ i : Fin d, (∀ j : Fin d, j < i → a j = b j) ∧ a i < b i))

def vectorOrder (d : ℕ) : LinearOrderedAddCommGroup (Fin d → ℤ) :=
  letI : IsStrictTotalOrder (Fin d → ℤ) vectorLT :=
    { toIsStrictOrder := (inferInstance : IsStrictOrder (Lex (Fin d → ℤ)) (· < ·))
      trichotomous := (Pi.isTrichotomous_lex (· < ·) (fun {_} => (· < ·)) IsWellFounded.wf).1 }
  letI : DecidableRel (@vectorLT d) := vectorDec
  { __ := (inferInstance : AddCommGroup (Fin d → ℤ))
    __ := linearOrderOfSTO (@vectorLT d)
    decidableEq := (inferInstance : DecidableEq (Fin d → ℤ))
    compare := fun a b => @compareOfLessAndEq (Fin d → ℤ) a b ⟨vectorLT⟩
      ((linearOrderOfSTO (@vectorLT d)).decidableLT a b) (inferInstance : DecidableEq (Fin d → ℤ))
    compare_eq_compareOfLessAndEq := fun _ _ => rfl
    add_le_add_left := by
      intro a b hab c
      rcases hab with he|⟨i,hi,hlt⟩
      · exact Or.inl (congrArg (fun t : Fin d → ℤ => c+t) he)
      · exact Or.inr ⟨i,fun j hj => congrArg (c j+·) (hi j hj),add_lt_add_left hlt _⟩ }

abbrev Point (x : Box) := Fin x.sides.length → ℤ

def cells (x : Box) : List (Point x) :=
  (List.finRange (volume x.h)).map (fun i => coords x.h i.val)

@[simp] theorem cells_length (x : Box) : (cells x).length = volume x.h := by simp [cells]

theorem cells_nodup (x : Box) : (cells x).Nodup := by
  apply (List.nodup_finRange _).map
  intro i j h
  exact Fin.ext (coords_inj x.sides_positive _ _ i.isLt j.isLt h)

theorem cells_exact (x : Box) : (cells x).toFinset = screen x.h := by
  ext p
  simp only [cells,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact coords_mem x.sides_positive i.val
  · intro hp
    obtain ⟨i,hi⟩ := (cellMap x.sides_positive).surjective ⟨p,hp⟩
    exact ⟨i,congrArg Subtype.val hi⟩

def rowImage (x : Box) (r : Fin (2^volume x.h)) : Finset (Point x) :=
  ((List.finRange (volume x.h)).filter fun i => r.val.testBit i.val).toFinset.image
    (fun i => coords x.h i.val)

theorem rowImage_exact (x : Box) (r : Fin (2^volume x.h)) :
    rowImage x r = ((layout x.sides_positive).row r).val := by
  ext p
  simp [rowImage,layout,rowMap,rowSupport,cellMap]

def positiveRows (x : Box) : RuleTable (Point x) :=
  ((List.finRange (2^volume x.h)).filter x.rowBit).toFinset.image (rowImage x)

theorem positiveRows_exact (x : Box) : positiveRows x = x.target := by
  ext E
  rw [target_rows]
  simp [positiveRows,rowImage_exact]

theorem positiveRows_subset (x : Box) : positiveRows x ⊆ (cells x).toFinset.powerset := by
  rw [positiveRows_exact,cells_exact]
  intro E hE
  obtain ⟨r,_,rfl⟩ := (target_rows x E).mp hE
  exact ((layout x.sides_positive).row r).property

theorem cells_nonempty (x : Box) : (cells x).toFinset.Nonempty := by
  rw [cells_exact]
  exact ⟨coords x.h 0,coords_mem x.sides_positive 0⟩

end Grid.GreedyRun
