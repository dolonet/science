import Grid.ScanPaths

/-! The two implication paths are checked one choice at a time. The
read-only checks implement local scans of the original encoded input. -/
namespace Grid.Scan
open Finset Implication
open Isolation (Term)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}
variable {r : Frame X D} {f : Family}

abbrev PathCounter (X : Finset G) := Fin (2*X.card+1)

/-- The empty-clause test scans the original clauses with the local
`limitedTo` check for the empty permitted set. -/
structure WalkChecks (r : Frame X D) (f : Family) where
  startOK : Cursor X → Bool
  start_correct : ∀ u, startOK u = true ↔ u.1.val ∈ domain r f
  edgeOK : Cursor X → Cursor X → Bool
  edge_correct : ∀ u v, edgeOK u v = true ↔ stepOK r f u v
  emptyOK : Bool
  empty_correct : emptyOK = true ↔
    someClause r f (fun t => limitedTo (domain r f) t (fun _ => False))
  fuel : PathCounter X
  fuel_correct : fuel.val = 2*(domain r f).card

inductive WalkChoice (X : Finset G)
  | start (u : Cursor X)
  | next (v : Cursor X)
  | stop

inductive WalkState (X : Finset G)
  | await
  | walking (start here : Cursor X) (remaining : PathCounter X) (returning : Bool)
  | accept
  | reject

def WalkState.accepted : WalkState X → Bool
  | .accept => true
  | _ => false

def WalkChecks.initial (checks : WalkChecks r f) : WalkState X :=
  if checks.emptyOK then .accept else .await

/-- This function consumes one choice. The state contains only two
cursors, a bounded counter, the direction bit and the state tag. -/
def WalkChecks.feed (checks : WalkChecks r f) :
    WalkState X → WalkChoice X → WalkState X
  | .accept, _ => .accept
  | .await, .start u =>
    if checks.startOK u then .walking u u checks.fuel false else .reject
  | .walking start here remaining returning, .next v =>
    if h : 0 < remaining.val then
      if checks.edgeOK here v then
        .walking start v ⟨remaining.val-1, by have := remaining.isLt; omega⟩ returning
      else .reject
    else .reject
  | .walking start here _ returning, .stop =>
    if returning then
      if here = start then .accept else .reject
    else
      if here = other start then .walking start (other start) checks.fuel true else .reject
  | _, _ => .reject

/-- List semantics of the feed loop. The list is the choice input, and is
never included in a state. A nondeterministic caller can use feed directly. -/
def WalkChecks.run (checks : WalkChecks r f) (s : WalkState X)
    (choices : List (WalkChoice X)) : WalkState X :=
  choices.foldl checks.feed s

@[simp] theorem WalkChecks.run_nil (checks : WalkChecks r f) (s : WalkState X) :
    checks.run s [] = s := rfl

@[simp] theorem WalkChecks.run_cons (checks : WalkChecks r f)
    (s : WalkState X) (c : WalkChoice X) (cs : List (WalkChoice X)) :
    checks.run s (c :: cs) = checks.run (checks.feed s c) cs := rfl

theorem WalkChecks.run_append (checks : WalkChecks r f) (s : WalkState X)
    (cs ds : List (WalkChoice X)) :
    checks.run s (cs ++ ds) = checks.run (checks.run s cs) ds := by
  exact List.foldl_append _ _ _ _

end Grid.Scan
