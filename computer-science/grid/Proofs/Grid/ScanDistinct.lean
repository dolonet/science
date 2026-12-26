import Grid.ScanGenerate

/-! Count distinct literals by testing whether this is their last
occurrence. The cursor on the suffix replaces a stored set. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

open Signed

def distinct (c : ℕ) : List (Point ι) → ℕ
  | [] => c
  | x :: t => distinct (if t.any (fun y => decide (x = y)) then c else c+1) t

theorem distinct_card (t : List (Point ι)) (c : ℕ) : distinct c t = c + t.toFinset.card := by
  induction t generalizing c with
  | nil => simp [distinct]
  | cons x t ih =>
    rw [distinct,ih]
    by_cases h : x ∈ t
    · have h' : x ∈ t.toFinset := List.mem_toFinset.mpr h
      simp [List.any_eq_true,h,insert_eq_of_mem h']
    · have h' : x ∉ t.toFinset := by simpa
      simp [List.any_eq_true,h,card_insert_of_not_mem h',Nat.add_assoc,Nat.add_comm]

def Ref.count (a : Ref X l) (s : Side) : ℕ :=
  match a with
  | none => 0
  | some (.inl t) => distinct 0 (readList (some t) s)
  | some (.inr (i,j,_)) => distinct 0 (readList (match s with | .pos => i | .neg => j) s)

theorem side_count (i : Option (RawIndex l)) (s : Side) :
    (readList i s).toFinset = side s (direct (i.map fetch)) := by
  ext
  rw [List.mem_toFinset,list_hit]

theorem count_spec (a : Ref X l) (s : Side) :
    Ref.count a s = (side s (lookup (unpack a))).card := by
  rcases a with _|⟨t|⟨i,j,z⟩⟩ <;> cases s <;>
    simp [Ref.count,distinct_card,side_count,unpack,side,lookup,direct]

def narrowRow (k : Case) (a : Ref X l) : Bool :=
  match k with
  | .two => decide (Ref.count a .pos + Ref.count a .neg ≤ 2)
  | .horn .horn => decide (Ref.count a .neg ≤ 1)
  | .horn .dualHorn => decide (Ref.count a .pos ≤ 1)
  | .general => true

theorem narrow_spec (k : Case) (a : Ref X l) : narrowRow k a = true ↔
    k.width ({lookup (unpack a)} : Finset (Term (Point ι))) := by
  cases k with
  | two => simp [narrowRow,Case.width,AtMost,Term.width,count_spec,side]
  | horn b => cases b <;> simp [narrowRow,Case.width,SignedHorn.Narrow,SignedHorn.Horn,
      SignedHorn.DualHorn,count_spec,side]
  | general => simp [narrowRow,Case.width]

def narrowAll (d : Tape X l) (r : Reg X l) (k : Case) :=
  rowsAll d r .proposed (narrowRow k)

theorem narrow_all (d : Tape X l) (r : Reg X l) (k : Case) :
    narrowAll d r k = true ↔ k.width r.frame.decode.proposal := by
  rw [← width_iff]
  exact rows_hit _ _ _ _ (fun t => k.width ({lookup t} : Finset (Term (Point ι)))) (narrow_spec k)

end Grid.Scan
