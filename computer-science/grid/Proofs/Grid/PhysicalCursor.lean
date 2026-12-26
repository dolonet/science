import Grid.ScanDecide
import Grid.ScanWalkIndexed

/-! Locating a point by scanning the given presentation of the screen.
The low bit of a path cursor stores its sign. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def locate (d : Tape X l) (x : ↥X) : {i : Fin X.card // d.cell i = x} :=
  match h : Fin.find (fun i => d.cell i = x) with
  | none => by
    exfalso
    obtain ⟨i,hi⟩ := d.complete.2 x
    exact False.elim ((Fin.find_eq_none_iff.mp h i) hi)
  | some i => ⟨i,Fin.find_spec (fun i => d.cell i = x) h⟩

theorem locate_at (d : Tape X l) (i : Fin X.card) :
    (locate d (d.cell i)).val = i := d.complete.1 (locate d (d.cell i)).property

def cursorCode (d : Tape X l) (u : Cursor X) : CursorIndex X :=
  ⟨2*(locate d u.1).val.val+u.2.toNat,by
    have := (locate d u.1).val.isLt
    have : u.2.toNat ≤ 1 := by cases u.2 <;> decide
    omega⟩

def cursorAt (d : Tape X l) (i : CursorIndex X) : Cursor X :=
  (d.cell ⟨i.val/2, by have := i.isLt; omega⟩, decide (i.val%2 = 1))

theorem cursor_roundtrip (d : Tape X l) (u : Cursor X) :
    cursorAt d (cursorCode d u) = u := by
  rcases u with ⟨x,b⟩
  have ha : (2*(locate d x).val.val+b.toNat)/2 = (locate d x).val.val := by
    cases b <;> simp [Bool.toNat]
    omega
  have hb : decide ((2*(locate d x).val.val+b.toNat)%2 = 1) = b := by
    cases b <;> simp [Bool.toNat]
    omega
  simp only [cursorAt,cursorCode,ha,hb,Fin.eta,(locate d x).property]

theorem cursor_right (d : Tape X l) (i : CursorIndex X) :
    cursorCode d (cursorAt d i) = i := by
  apply Fin.ext
  simp only [cursorCode,cursorAt,locate_at]
  by_cases h : i.val%2 = 1 <;> simp [h] <;> omega

def cursorEquiv (d : Tape X l) : Cursor X ≃ CursorIndex X :=
  ⟨cursorCode d,cursorAt d,cursor_roundtrip d,cursor_right d⟩

def indexed (d : Tape X l) (r : Reg X l) (f : Family) : IndexedWalkChecks X :=
  let w := walkChecks d r f
  ⟨fun i => w.startOK (cursorAt d i),fun i j => w.edgeOK (cursorAt d i) (cursorAt d j),
   w.emptyOK,w.fuel,fun i => cursorCode d (other (cursorAt d i))⟩

theorem indexed_spec (d : Tape X l) (r : Reg X l) (f : Family) :
    let w := indexed d r f
    (∃ cs, cs.length ≤ 4*(domain r.frame f).card+3 ∧ IndexedWalkChecks.accepted (w.run w.initial cs) = true)
      ↔ guess r.frame f := by
  apply IndexedWalkChecks.accepts_of_scans _ (cursorEquiv d)
  · intro u
    simpa only [indexed,cursorEquiv,Equiv.coe_fn_mk,cursor_roundtrip] using
      (walkChecks d r f).start_correct u
  · intro u v
    simpa only [indexed,cursorEquiv,Equiv.coe_fn_mk,cursor_roundtrip] using
      (walkChecks d r f).edge_correct u v
  · exact (walkChecks d r f).empty_correct
  · exact (walkChecks d r f).fuel_correct
  · intro u
    simp [indexed,cursorEquiv,cursor_roundtrip]

end Grid.Scan
