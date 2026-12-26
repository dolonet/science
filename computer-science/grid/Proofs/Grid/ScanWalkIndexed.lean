import Grid.ScanWalkSpace

/-! Indexed interface for a caller whose window addresses are machine
words. The executable state and choices contain only finite numbers. -/
namespace Grid.Scan
open Finset
open Isolation (Term)

abbrev IndexedChoice (X : Finset G) := Option (Bool × CursorIndex X)

structure IndexedWalkChecks (X : Finset G) where
  startOK : CursorIndex X → Bool
  edgeOK : CursorIndex X → CursorIndex X → Bool
  emptyOK : Bool
  fuel : PathCounter X
  flip : CursorIndex X → CursorIndex X

namespace IndexedWalkChecks

variable {X : Finset G}

def initial (checks : IndexedWalkChecks X) : WalkRegisters X :=
  if checks.emptyOK then .inl 1 else .inl 0

def accepted : WalkRegisters X → Bool
  | .inl i => decide (i = 1)
  | .inr _ => false

def feed (checks : IndexedWalkChecks X) :
    WalkRegisters X → IndexedChoice X → WalkRegisters X
  | .inl tag, choice =>
    if tag = 1 then .inl 1
    else if tag = 0 then
      match choice with
      | some (false,u) =>
        if checks.startOK u then .inr (u,u,checks.fuel,false) else .inl 2
      | _ => .inl 2
    else .inl 2
  | .inr (base,here,remaining,returning), choice =>
    match choice with
    | some (true,v) =>
      if h : 0 < remaining.val then
        if checks.edgeOK here v then
          .inr (base,v,⟨remaining.val-1, by have := remaining.isLt; omega⟩,returning)
        else .inl 2
      else .inl 2
    | none =>
      if returning then
        if here = base then .inl 1 else .inl 2
      else
        if here = checks.flip base then .inr (base,checks.flip base,checks.fuel,true) else .inl 2
    | some (false,_) => .inl 2

def run (checks : IndexedWalkChecks X) (s : WalkRegisters X)
    (choices : List (IndexedChoice X)) : WalkRegisters X :=
  choices.foldl checks.feed s

section Specifications
variable [AddCommGroup G] [DecidableEq G] {D : Finset (Term G)}
variable {r : Frame X D} {f : Family}

/-- The implementation of the three local scans is the caller's. Their
output agrees even when cursor indices use a different cell order. -/
structure Matches (coded : IndexedWalkChecks X) (source : WalkChecks r f)
    (index : Cursor X ≃ CursorIndex X) : Prop where
  start : ∀ u, coded.startOK (index u) = source.startOK u
  edge : ∀ u v, coded.edgeOK (index u) (index v) = source.edgeOK u v
  empty : coded.emptyOK = source.emptyOK
  budget : coded.fuel = source.fuel
  other : ∀ u, coded.flip (index u) = index (other u)

variable {coded : IndexedWalkChecks X} {source : WalkChecks r f}
variable {index : Cursor X ≃ CursorIndex X} (h : coded.Matches source index)

theorem initial_matches :
    coded.initial = source.initial.registers index := by
  simp only [initial,WalkChecks.initial,h.empty]
  split <;> rfl

theorem accepted_matches (s : WalkState X) :
    accepted (s.registers index) = s.accepted := by
  cases s <;> rfl

theorem feed_matches (s : WalkState X) (c : WalkChoice X) :
    coded.feed (s.registers index) (c.registers index) = (source.feed s c).registers index := by
  cases s with
  | accept | reject | await =>
    cases c <;> simp [feed,WalkChecks.feed,WalkState.registers,WalkChoice.registers,h.start,h.budget] <;>
      first | rfl | split <;> rfl
  | walking u v remaining phase =>
    cases c with
    | start _ => rfl
    | next w =>
      simp only [WalkState.registers,WalkChoice.registers,feed,WalkChecks.feed,h.edge]
      split
      · split <;> rfl
      · rfl
    | stop =>
      cases phase <;>
        simp only [WalkState.registers,WalkChoice.registers,feed,WalkChecks.feed,
          h.other,h.budget,Bool.false_eq_true,if_false,if_true,Equiv.apply_eq_iff_eq] <;>
        split <;> rfl

theorem run_matches (s : WalkState X) (cs : List (WalkChoice X)) :
    coded.run (s.registers index) (cs.map (WalkChoice.registers index)) =
      (source.run s cs).registers index := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change coded.run (coded.feed (s.registers index) (c.registers index))
      (cs.map (WalkChoice.registers index)) =
      (source.run (source.feed s c) cs).registers index
    rw [feed_matches h,ih]

private def choiceAt (index : Cursor X ≃ CursorIndex X) : IndexedChoice X → WalkChoice X
  | none => .stop
  | some (false,u) => .start (index.symm u)
  | some (true,v) => .next (index.symm v)

@[simp] private theorem registers_choiceAt (c : IndexedChoice X) :
    (choiceAt index c).registers index = c := by
  rcases c with _ | ⟨b,i⟩
  · rfl
  · cases b <;> simp [choiceAt,WalkChoice.registers]

theorem accepts_bounded_iff :
    (∃ choices : List (IndexedChoice X), choices.length ≤ 4*(domain r f).card+3 ∧
      accepted (coded.run coded.initial choices) = true) ↔ guess r f := by
  have preserve (cs : List (WalkChoice X)) :
      accepted (coded.run coded.initial (cs.map (WalkChoice.registers index))) =
        (source.run source.initial cs).accepted := by
    rw [initial_matches h,run_matches h,accepted_matches]
  constructor
  · rintro ⟨cs,_,hs⟩
    have e : (cs.map (choiceAt index)).map (WalkChoice.registers index) = cs := by
      simp [List.map_map,Function.comp_def]
    apply source.sound (cs.map (choiceAt index))
    rwa [← preserve,e]
  · intro hs
    obtain ⟨cs,hl,ha⟩ := source.accepts_bounded_iff.mpr hs
    refine ⟨cs.map (WalkChoice.registers index),by simpa using hl,?_⟩
    rwa [preserve]

/-- Convenience form for a bit runner with direct correctness certificates
for its local scans and a chosen cursor numbering. -/
theorem accepts_of_scans (coded : IndexedWalkChecks X)
    (index : Cursor X ≃ CursorIndex X)
    (atStart : ∀ u, coded.startOK (index u) = true ↔ u.1.val ∈ domain r f)
    (hasEdge : ∀ u v, coded.edgeOK (index u) (index v) = true ↔ stepOK r f u v)
    (hasEmpty : coded.emptyOK = true ↔
      someClause r f (fun t => limitedTo (domain r f) t (fun _ => False)))
    (hasFuel : coded.fuel.val = 2*(domain r f).card)
    (doesFlip : ∀ u, coded.flip (index u) = index (other u)) :
    (∃ choices : List (IndexedChoice X), choices.length ≤ 4*(domain r f).card+3 ∧
      accepted (coded.run coded.initial choices) = true) ↔ guess r f := by
  let source : WalkChecks r f :=
    ⟨fun u => coded.startOK (index u), atStart,
      fun u v => coded.edgeOK (index u) (index v), hasEdge,
      coded.emptyOK, hasEmpty, coded.fuel, hasFuel⟩
  have matching : coded.Matches source index :=
    ⟨fun _ => rfl,fun _ _ => rfl,rfl,rfl,doesFlip⟩
  exact accepts_bounded_iff matching

end Specifications
end IndexedWalkChecks
end Grid.Scan
