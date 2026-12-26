import Grid.PhysicalSchedule

/-! Address arithmetic for the low bit, current endpoint and active
cell. No directory search is needed to recover an index just read.
This supplies a version of the path machine with numeric flip. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def low (v : CursorIndex X) : Fin X.card :=
  ⟨v.val/2, by have := v.isLt; omega⟩

def signBit (v : CursorIndex X) : Bool := decide (v.val%2 = 1)

def toggle (v : CursorIndex X) : CursorIndex X :=
  ⟨2*(low (X:=X) v).val + (!signBit (X:=X) v).toNat, by
    have := (low (X:=X) v).isLt
    have ht : (!signBit (X:=X) v).toNat ≤ 1 := by cases signBit (X:=X) v <;> decide
    omega⟩

theorem toggle_correct (D : Tape X l) (v : CursorIndex X) :
    toggle (X:=X) v = cursorCode D (other (cursorAt D v)) := by
  apply Fin.ext
  simp only [toggle,low,signBit,other,cursorCode,cursorAt,locate_at]

theorem ref_roundtrip (D : Tape X l) (i : Fin X.card) (b : Bool) :
    refArg D (D.cell i,b) = cellArg (X:=X) i := by
  apply Subtype.ext
  simp [refArg,named,cellArg,locate_at]

def literal (v : CursorIndex X) (s : Bool) (x : Arg X 5) : Plan X B 8 :=
  .both (eqArg x (cellArg (low (X:=X) v))) (.bit (decide (s = signBit (X:=X) v)))

theorem literal_correct (D : Tape X l) (v : CursorIndex X) (s : Bool) (x : Arg X 5) :
    literal (B:=B) v s x = sameLit (B:=B) D (cursorAt D v) s x := by
  rw [sameLit,cursorAt,ref_roundtrip]
  rfl

def offered (u v : CursorIndex X) : Query X B 12 :=
  fun s x => .lift (by decide)
    (alt (literal u s x) (literal (toggle (X:=X) v) s x))

theorem offered_correct (D : Tape X l) (u v : CursorIndex X) :
    offered (X:=X) (B:=B) u v = pair D (cursorAt D u) (cursorAt D v) := by
  funext s x
  rw [offered,pair,literal_correct D,literal_correct D,toggle_correct D,cursor_roundtrip]

def startAt (F : Book D) (r : Reg X l) (f : Family) (i : Fin X.card) : Plan X B 15 :=
  active F r f ((cellArg i).raise (by decide))

def edgeAt (F : Book D) (r : Reg X l) (f : Family) (u v : CursorIndex X) : Plan X B 32 :=
  .lift (by decide) (.both (startAt F r f (low (X:=X) u))
    (.both (startAt F r f (low (X:=X) v)) (can F r f (offered u v))))

theorem start_value (F : Book D) (r : Reg X l) (f : Family) (i : Fin X.card) (b : Bool) :
    start F r f (D.cell i,b) = startAt F r f i := by
  rw [start,ref_roundtrip]; rfl

theorem edge_value (F : Book D) (r : Reg X l) (f : Family) (u v : CursorIndex X) :
    edge F r f (cursorAt D u) (cursorAt D v) = edgeAt F r f u v := by
  rw [edge,edgeAt,offered_correct D,cursorAt,cursorAt,start_value,start_value]; rfl

def newActive (F : Book D) (r : Reg X l) (f : Family) (i : ℕ) :=
  if h : i < X.card then (startAt F r f ⟨i,h⟩).answer D else false

def indexMachine (F : Book D) (r : Reg X l) (f : Family) : IndexedWalkChecks X where
  startOK i := (startAt F r f (low (X:=X) i)).answer D
  edgeOK i j := (edgeAt F r f i j).answer D
  emptyOK := (can F r f emptyQuery).answer D
  fuel := ⟨2 * min X.card (tally (newActive F r f) 0 X.card),by omega⟩
  flip := toggle (X:=X)

theorem index_machine (F : Book D) (r : Reg X l) (f : Family) :
    indexMachine F r f = machine F r f := by
  have he : newActive F r f = activeAt F r f := by
    funext x
    simp [newActive,activeAt,start_value]
  have ht : toggle (X:=X) = fun v => cursorCode D (other (cursorAt D v)) :=
    funext (toggle_correct D)
  simp only [indexMachine,machine,he,ht,edge_value]
  simp only [cursorAt,start_value]
  rfl

theorem indexed_paths {E : Tape (screen n) l} (hn : ∀ i, 1 ≤ n i)
    (F : Book E) (r : Reg (screen n) l) (f : Family) :
    let w := indexMachine F r f
    (∃ cs, cs.length ≤ 4*(domain r.frame f).card+3 ∧
      IndexedWalkChecks.accepted (w.run w.initial cs) = true) ↔ guess r.frame f := by
  rw [index_machine]
  exact path_spec hn F r f

end Grid.Physical
