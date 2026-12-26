import Grid.PhysicalPlan

/-! A literal reference is an address in the read-only cell directory.
The supplied layout permits arbitrary order and repeated addresses. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}

def projected (t : Raw (Fin d) B) (s : Side) :=
  match s with | .pos => t.pos | .neg => t.neg

structure Book (D : Tape X l) where
  row : Fin l.length → Side → List (Fin X.card)
  correct : ∀ i s, (row i s).map (coords D) = projected (l.get i) s

variable {D : Tape X l}

theorem projected_inside (D : Tape X l) (i : Fin l.length) (s : Side)
    (x : Point (Fin d)) (h : x ∈ projected (l.get i) s) : x ∈ X := by
  have ha := D.listing.refs (l.get i) (List.get_mem ..)
  cases s with
  | pos => exact ha.1 x h
  | neg => exact ha.2 x h

def printedBook (D : Tape X l) : Book D where
  row i s := (projected (l.get i) s).attach.map
    (fun x => (locate D ⟨x.val,projected_inside D i s x.val x.property⟩).val)
  correct i s := by
    rw [List.map_map]
    have h (x : {x // x ∈ projected (l.get i) s}) :
        coords D (locate D ⟨x.val,projected_inside D i s x.val x.property⟩).val = x.val :=
      congrArg Subtype.val (locate D _).property
    simp only [Function.comp_def,h,List.attach_map_val]

theorem Book.length (F : Book D) (i : Fin l.length) (s : Side) : (F.row i s).length ≤ B := by
  rw [← List.length_map _ (coords D),F.correct]
  cases s with
  | pos => exact (l.get i).hp
  | neg => exact (l.get i).hn

def Book.list (F : Book D) (i : Option (RawIndex l)) (s : Side) :=
  match i with | none => [] | some j => F.row j.val s

theorem Book.list_read (F : Book D) (i : Option (RawIndex l)) (s : Side) :
    (F.list i s).map (coords D) = readList i s := by
  cases i with
  | none => rfl
  | some j => rw [Book.list,F.correct]; cases s <;> rfl

theorem Book.length_bound (F : Book D) (i : Option (RawIndex l)) (s : Side) :
    (F.list i s).length ≤ B := by
  rw [← List.length_map _ (coords D),F.list_read]
  exact list_size i s

abbrev Arg (X : Finset (Point (Fin d))) (k : ℕ) := {a : Addr X // a.length ≤ k}

variable {a b k i : ℕ}

def Arg.raise (x : Arg X a) (h : a ≤ b) : Arg X b := ⟨x.val,x.property.trans h⟩

def Arg.add (x : Arg X a) (y : Arg X b) : Arg X (a+b) :=
  ⟨x.val ++ y.val,by rw [List.length_append]; exact Nat.add_le_add x.property y.property⟩

def Arg.neg (x : Arg X a) : Arg X a :=
  ⟨inverse x.val,by rw [inverse,List.length_map]; exact x.property⟩

def cellArg (j : Fin X.card) : Arg X 1 := ⟨[⟨j,false⟩],le_rfl⟩
def shifted (D : Tape X l) (z : Offset X) : Arg X 2 := ⟨shiftBy D z,le_rfl⟩

@[simp] theorem cell_meaning (j : Fin X.card) (D : Tape X l) :
    denote D (cellArg (X:=X) j).val = coords D j := by
  funext _
  simp [cellArg,denote,signedSum,ScanDigits.atAxis,SignedRow.value]

def eqArg (x : Arg X a) (y : Arg X b) : Plan X B (a+b+1) :=
  .same x.val y.val (Nat.add_le_add x.property y.property)

end Grid.Physical
