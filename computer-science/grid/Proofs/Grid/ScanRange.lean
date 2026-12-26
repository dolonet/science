import Grid.ScanRaw

/-! A scan invokes its continuation on one index at a time. A repeated
index or a repeated payload is harmless. No deduplication pass is needed. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)

def below (m : ℕ) (p : Fin m → Bool) : (i : ℕ) → i ≤ m → Bool
  | 0, _ => true
  | i+1, h => p ⟨i,h⟩ && below m p i (Nat.le_of_succ_le h)

theorem below_spec (m : ℕ) (p : Fin m → Bool) (i : ℕ) (h : i ≤ m) :
    below m p i h = true ↔ ∀ j : Fin m, j.val < i → p j = true := by
  induction i with
  | zero => simp [below]
  | succ i ih =>
    rw [below,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · exact h₂ _ lt
      · exact (Fin.ext eq : j = ⟨i,h⟩) ▸ h₁
    · intro a
      exact ⟨a _ (Nat.lt_succ_self _), fun j hj => a j (Nat.lt_succ_of_lt hj)⟩

abbrev All (α : Type) := (α → Bool) → Bool

def Hits {α : Type} (s : All α) (P : α → Prop) : Prop :=
  ∀ p : α → Bool, s p = true ↔ ∀ i, P i → p i = true

def rangeAll (m : ℕ) : All (Fin m) := fun p => below m p m le_rfl

theorem range_hit (m : ℕ) (p : Fin m → Bool) :
    rangeAll m p = true ↔ ∀ i, p i = true := by
  rw [rangeAll,below_spec]
  exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩

def existsAt {α : Type} (s : All α) (p : α → Bool) : Bool := !s (fun i => !p i)

theorem any_hit {α : Type} {s : All α} {P : α → Prop} (h : Hits s P) (p : α → Bool) :
    existsAt s p = true ↔ ∃ i, P i ∧ p i = true := by
  have hn (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  unfold Hits at h
  simp only [existsAt,hn,h]
  push_neg
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def rawAll (l : List (Raw ι B)) : All (RawIndex l) :=
  fun p => rangeAll l.length (fun i =>
    if h : consistent (l.get i) = true then p ⟨i,h⟩ else true)

theorem raw_hit (l : List (Raw ι B)) (p : RawIndex l → Bool) :
    rawAll l p = true ↔ ∀ i, p i = true := by
  simp only [rawAll,range_hit]
  constructor
  · rintro h ⟨i,hi⟩
    simpa [hi] using h i
  · intro h i
    split
    · apply h
    · rfl

structure Tape (X : Finset (Point ι)) (l : List (Raw ι B)) where
  listing : Listing X l
  cell : Fin X.card → ↥X
  complete : Function.Bijective cell

def cellsAll (a : Tape X l) : All ↥X :=
  fun p => rangeAll X.card (fun i => p (a.cell i))

theorem cells_hit (a : Tape X l) (p : ↥X → Bool) :
    cellsAll a p = true ↔ ∀ i, p i = true := by
  rw [cellsAll,range_hit]
  exact (a.complete.2.forall (p := fun i => p i = true)).symm

def offsetsAll (a : Tape X l) : All (Offset X) :=
  fun p => cellsAll a (fun i => cellsAll a (fun j => p (i,j)))

theorem offsets_hit (a : Tape X l) (p : Offset X → Bool) :
    offsetsAll a p = true ↔ ∀ z, p z = true := by
  simp [offsetsAll,cells_hit,Offset]

end Grid.Scan
