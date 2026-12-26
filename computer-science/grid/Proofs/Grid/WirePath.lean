import Grid.WireClause

/-! Indexed walks and disagreement images over the framed reader. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def live (P : Port F) (r : State X l) (f : Family) (i : Fin X.card) : Plan X B 15 :=
  onSite P r f ((cellArg i).raise (by decide))

theorem live_eq (P : Port F) (r : State X l) (f : Family) (i : Fin X.card) :
    live P r f i = startAt F (restore D r) f i := site_eq _ _ _ _

def transition (P : Port F) (r : State X l) (f : Family) (u v : CursorIndex X) : Plan X B 32 :=
  .lift (by decide) (.both (live P r f (low (X:=X) u))
    (.both (live P r f (low (X:=X) v)) (choose P r f (offered u v))))

def counts (P : Port F) (r : State X l) (f : Family) (i : ℕ) :=
  if h : i < X.card then answer P (live P r f ⟨i,h⟩) else false

def path (P : Port F) (r : State X l) (f : Family) : IndexedWalkChecks X where
  startOK i := answer P (live P r f (low (X:=X) i))
  edgeOK i j := answer P (transition P r f i j)
  emptyOK := answer P (choose P r f emptyQuery)
  fuel := ⟨2 * min X.card (tally (counts P r f) 0 X.card),by omega⟩
  flip := toggle (X:=X)

theorem path_eq (P : Port F) (r : State X l) (f : Family) :
    path P r f = indexMachine F (restore D r) f := by
  have he : counts P r f = newActive F (restore D r) f := by
    funext j
    simp only [counts,newActive,answer_eq,live_eq]
  simp only [path,he,transition,choose_eq,live_eq,answer_eq]
  rfl

def checkImage (P : Port F) (r : State X l) (f : Family) : ReaderStep Bool :=
  fun s =>
    let t := s.take X.card
    let v := fun j : Fin X.card => (t.get? j.val).getD false
    (answer P (cleanTest P r f (i:=17) (fun u x => invert (!u) (shade P r f v x))),s.drop X.card)

theorem image_eq (P : Port F) (r : State X l) (f : Family) :
    checkImage P r f = imageBlock F (restore D r) f := by
  funext s
  simp only [checkImage,clean_eq,shade_eq,answer_eq]
  rfl

end Grid.Physical.Wire
