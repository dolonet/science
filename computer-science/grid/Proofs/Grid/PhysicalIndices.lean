import Grid.PhysicalVisit

/-! Consistency and multiplicity tests inspect cell indices. Each
literal is compared with a list of length at most B. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

theorem coords_injective (D : Tape X l) : Function.Injective (coords D) :=
  fun _ _ h => D.complete.1 (Subtype.ext h)

def keep (F : Book D) (i : Fin l.length) :=
  (F.row i .pos).all fun x => (F.row i .neg).all fun y => decide (x ≠ y)

theorem keep_eq (F : Book D) (i : Fin l.length) :
    keep F i = consistent (l.get i) := by
  have ha : (l.get i).pos = (F.row i .pos).map (coords D) := (F.correct _ .pos).symm
  have hb : (l.get i).neg = (F.row i .neg).map (coords D) := (F.correct _ .neg).symm
  apply Bool.eq_iff_iff.mpr
  rw [keep,consistent,ha,hb]
  simp [List.all_eq_true,(coords_injective D).eq_iff]

def raw (F : Book D) (p : RawIndex l → Plan X B i) : Plan X B (i+2) :=
  .all D.listing.terms (fun t =>
    if h : keep F t = true then
      .lift (Nat.le_succ _) (p ⟨t,(keep_eq F t) ▸ h⟩)
    else .lift (by omega) (.bit true))

theorem raw_spec (F : Book D) (p : RawIndex l → Plan X B i) :
    (raw F p).answer D = true ↔ ∀ t, (p t).answer D = true := by
  rw [raw,plan_all]
  constructor
  · rintro h ⟨t,ht⟩
    have hg : keep F t = true := (keep_eq F t).trans ht
    simpa only [dif_pos hg,Plan.answer] using h t
  · intro h t
    split
    · exact h _
    · rfl

def countRefs (c : ℕ) : List (Fin j) → ℕ
  | [] => c
  | x :: t => countRefs (if t.any (fun y => decide (x = y)) then c else c+1) t

theorem count_read (D : Tape X l) (c : ℕ) (xs : List (Fin X.card)) :
    countRefs c xs = distinct c (xs.map (coords D)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons j xs ih =>
    rw [countRefs,List.map_cons,distinct,ih]
    simp [List.any_eq_true,(coords_injective D).eq_iff]

def fieldSize (F : Book D) (u : Ref X l) (s : Side) :=
  countRefs 0 (F.list (single u s) s)

theorem field_size (F : Book D) (u : Ref X l) (s : Side) :
    fieldSize F u s = Ref.count u s := by
  rw [fieldSize,count_read D,F.list_read]
  rcases u with _|⟨t|⟨a,b,z⟩⟩ <;> cases s <;> rfl

def rowWidth (F : Book D) (u : Ref X l) : Signed.Case → Bool
  | .two => decide (fieldSize F u .pos + fieldSize F u .neg ≤ 2)
  | .horn .horn => decide (fieldSize F u .neg ≤ 1)
  | .horn .dualHorn => decide (fieldSize F u .pos ≤ 1)
  | .general => true

theorem width_read (F : Book D) (u : Ref X l) (k : Signed.Case) :
    rowWidth F u k = narrowRow k u := by
  cases k with
  | horn b => cases b <;> simp [rowWidth,narrowRow,field_size]
  | _ => simp [rowWidth,narrowRow,field_size]

def comparisons : List (Fin j) → ℕ
  | [] => 0
  | _::s => s.length + comparisons s

theorem comparisons_le (xs : List (Fin j)) : comparisons xs ≤ xs.length^2 := by
  induction xs with
  | nil => simp [comparisons]
  | cons x s ih =>
    rw [comparisons,List.length_cons,Nat.succ_eq_add_one,add_sq]
    omega

theorem reference_bounds (F : Book D) (u : Ref X l) (s : Side) (t : Fin l.length) :
    comparisons (F.list (single u s) s) ≤ B^2 ∧
    (F.row t .pos).length * (F.row t .neg).length ≤ B^2 := by
  refine ⟨(comparisons_le _).trans (Nat.pow_le_pow_left (F.length_bound _ _) 2),?_⟩
  rw [pow_two]
  exact Nat.mul_le_mul (F.length _ _) (F.length _ _)

end Grid.Physical
