import Grid.SingleProgram

/-! The two initialization steps and the input scan up to the
separator. No guessed symbol can alter the given input. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def looking (xs : List Symbol) (j : ℕ) : Point P :=
  ⟨.inl 2,j,wall xs⟩

def guess (x w : Bits) : Point P :=
  ⟨.inl 3,(words x w).length,wall (words x w)⟩

theorem prepared (x : Bits) :
    Follows (program P pick) 2 ((program P pick).startOn glyph x)
      (looking P (x.map Symbol.digit) 0) := by
  let f := bare (k:=k) (x.map Symbol.digit)
  have he : (program P pick).load glyph x = f := by
    funext j
    simp only [System.load,f,bare,List.get?_map]
    split <;> cases x.get? j.toNat <;> rfl
  change Follows (program P pick) 2 ⟨.inl 0,0,(program P pick).load glyph x⟩ _
  rw [he]
  refine .cons (t:=⟨.inl 1,-1,f⟩) (by intro h; cases h) (fun _ => ?_)
    (.one (by intro h; cases h) (fun _ => ?_))
  · change Snapshot.mk _ _ (Control.assign f 0 (f 0)) = _
    rw [keep]; rfl
  · rfl

theorem scan_cell (xs : List Symbol) (j : ℕ) (h : j < xs.length) :
    Follows (program P pick) 1 (looking P xs j) (looking P xs (j+1)) := by
  apply Follows.one (by intro h; cases h)
  intro c
  have he : (Stacks.slot (wall (k:=k) xs j) 1).isSome = true := by
    rw [wall_at,List.get?_eq_get h]; exact congrArg Option.isSome (Stacks.slot_edit_same ..)
  change Snapshot.mk _ _ _ = _
  simp [program,System.next,looking,command,he,keep,Motion.delta]

theorem scan_word (xs : List Symbol) (n : ℕ) (h : n ≤ xs.length) :
    Follows (program P pick) n (looking P xs 0) (looking P xs n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact (ih (by omega)).append (scan_cell P pick xs n h)

theorem separator (x : Bits) :
    Follows (program P pick) 1 (looking P (x.map Symbol.digit) (x.map Symbol.digit).length)
      (guess P x []) := by
  apply Follows.one (by intro h; cases h)
  intro c
  have he : (Stacks.slot (wall (k:=k) (x.map Symbol.digit) (x.map Symbol.digit).length) 1).isSome =
      false := by rw [wall_end]; rfl
  simp only [program,System.next,looking,command,he]
  simp [guess,words,Motion.delta]
  simpa only [List.length_map] using wall_append (k:=k) (x.map Symbol.digit) .openTree

theorem prefix_run (x : Bits) :
    Follows (program P pick) (2+x.length+1) ((program P pick).startOn glyph x)
      (guess P x []) := by
  have h := ((prepared P pick x).append
    (scan_word P pick (x.map Symbol.digit) _ le_rfl)).append (separator P pick x)
  simpa only [List.length_map] using h

end Grid.SingleTape
