import Grid.ScanTicket

/-! Continuation scans implement both senses of a finite fold.
Their effects on the answer are positive, including existential scans. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def vote {α : Type} (f : Fold) (s : All α) (p : α → Bool) : Bool :=
  match f with
  | .all => s p
  | .any => existsAt s p

def Enumerates {α β : Type} (s : All α) (g : α → β) (S : Finset β) :=
  ∀ (p : α → Bool) (P : β → Prop), (∀ i, p i = true ↔ P (g i)) →
    (s p = true ↔ ∀ i ∈ S, P i)

theorem vote_iff {α β : Type} {s : All α} {g : α → β} {S : Finset β}
    (hs : Enumerates s g S) (f : Fold) (p : α → Bool) (P : β → Prop)
    (h : ∀ i, p i = true ↔ P (g i)) :
    vote f s p = true ↔ f.eval S P := by
  cases f with
  | all => exact hs p P h
  | any =>
    rw [vote,existsAt,bnot_true,hs _ (fun j => ¬P j) (fun i =>
      (bnot_true _).trans (not_congr (h i)))]
    push_neg
    rfl

theorem enum_cells (d : Tape X l) : Enumerates (cellsAll d) id univ := by
  intro p P h
  simp [cells_hit,h]

theorem enum_offsets (d : Tape X l) : Enumerates (offsetsAll d) id univ := by
  intro p P h
  simp [offsets_hit,h]

theorem enum_raw (l : List (Raw ι B)) : Enumerates (rawAll l) fetch univ := by
  intro p P h
  simp only [raw_hit,h,mem_univ,true_implies]
  exact fetch_all l P

theorem enum_rows (d : Tape X l) (r : Reg X l) (s : Source) :
    Enumerates (rowsAll d r s) unpack (rowsAt r.frame s) := rows_hit d r s

def Positive {α : Type} (s : All α) : Prop :=
  ∀ (p q : α → Bool), (∀ i, p i = true → q i = true) → s p = true → s q = true

theorem positive_cells (d : Tape X l) : Positive (cellsAll d) := by
  intro p q h
  simp only [cells_hit]
  exact fun hp i => h i (hp i)

theorem positive_offsets (d : Tape X l) : Positive (offsetsAll d) := by
  intro p q h
  simp only [offsets_hit]
  exact fun hp i => h i (hp i)

theorem positive_raw (l : List (Raw ι B)) : Positive (rawAll l) := by
  intro p q h
  simp only [raw_hit]
  exact fun hp i => h i (hp i)

theorem positive_rows (d : Tape X l) (r : Reg X l) (s : Source) :
    Positive (rowsAll d r s) := by
  intro p q h
  cases s with
  | input =>
    simp only [rowsAll,raw_hit]
    exact fun hp i => h _ (hp i)
  | proposed =>
    simp only [rowsAll,offsets_hit,Bool.or_eq_true]
    exact fun hp i => (hp i).imp_right (h _)

theorem vote_mono {α : Type} {s : All α} (hs : Positive s)
    (f : Fold) (p q : α → Bool) (h : ∀ i, p i = true → q i = true) :
    vote f s p = true → vote f s q = true := by
  cases f with
  | all => exact hs p q h
  | any =>
    rw [vote,vote,existsAt,existsAt,bnot_true,bnot_true]
    exact mt (hs _ _ (fun i => (bnot_true _).mpr ∘ mt (h i) ∘ (bnot_true _).mp))

end Grid.Scan
