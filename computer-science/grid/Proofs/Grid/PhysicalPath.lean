import Grid.PhysicalLimited

/-! Addressed checks, active-domain counter and indexed path control.
The counter pass and both edge queries use the same domain test. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def start (F : Book D) (r : Reg X l) (f : Family) (v : Cursor X) : Plan X B 15 :=
  active F r f ((refArg D v).raise (by decide))

def edge (F : Book D) (r : Reg X l) (f : Family) (u v : Cursor X) : Plan X B 32 :=
  .lift (by decide) (.both (start F r f u)
    (.both (start F r f v) (can F r f (pair D u v))))

def activeAt (F : Book D) (r : Reg X l) (f : Family) (i : ℕ) :=
  if h : i < X.card then
    (start F r f (D.cell ⟨i,h⟩,false)).answer D
  else false

def fuel (F : Book D) (r : Reg X l) (f : Family) : PathCounter X :=
  ⟨2 * min X.card (tally (activeAt F r f) 0 X.card), by omega⟩

def machine (F : Book D) (r : Reg X l) (f : Family) : IndexedWalkChecks X where
  startOK i := (start F r f (cursorAt D i)).answer D
  edgeOK i j := (edge F r f (cursorAt D i) (cursorAt D j)).answer D
  emptyOK := (can F r f emptyQuery).answer D
  fuel := fuel F r f
  flip i := cursorCode D (other (cursorAt D i))

variable {E : Tape (screen n) l}

theorem start_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (u : Cursor (screen n)) :
    (start F r f u).answer E = true ↔ u.1.val ∈ domain r.frame f := by
  rw [start,active_spec hn]
  simp [Arg.raise,refArg]

theorem edge_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (u v : Cursor (screen n)) :
    (edge F r f u v).answer E = true ↔ stepOK r.frame f u v := by
  rw [edge,lift_answer,both_answer,both_answer,start_spec hn,start_spec hn,
    can_spec hn F r f _ _ (pair_spec hn E u v)]
  rfl

theorem fuel_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family) :
    (fuel F r f).val = 2*(domain r.frame f).card := by
  have hh : activeAt F r f = activeBit E r f := by
    funext j
    rw [activeAt,activeBit]
    split
    · exact Bool.eq_iff_iff.mpr ((start_spec hn F r f _).trans (inside_spec E r f _).symm)
    · rfl
  change 2 * min _ (tally _ _ _) = _
  rw [hh,← activeSize,active_size,min_eq_right (card_le_card (domain_sub ..))]

theorem path_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family) :
    let w := machine F r f
    (∃ cs, cs.length ≤ 4*(domain r.frame f).card+3 ∧
      IndexedWalkChecks.accepted (w.run w.initial cs) = true) ↔ guess r.frame f := by
  apply IndexedWalkChecks.accepts_of_scans _ (cursorEquiv E)
  · intro u
    simpa only [machine,cursorEquiv,Equiv.coe_fn_mk,cursor_roundtrip] using
      start_spec hn F r f u
  · intro u v
    simpa only [machine,cursorEquiv,Equiv.coe_fn_mk,cursor_roundtrip] using
      edge_spec hn F r f u v
  · exact can_spec hn F r f _ _ (empty_spec E)
  · exact fuel_spec hn F r f
  · intro u
    simp [machine,cursorEquiv,cursor_roundtrip]

end Grid.Physical
