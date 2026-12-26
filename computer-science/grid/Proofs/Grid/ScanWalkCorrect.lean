import Grid.ScanWalkSound

namespace Grid.Scan
open Finset Succinct Implication
open Isolation (Term)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}
variable {r : Frame X D} {f : Family}

private theorem replayWalk (checks : WalkChecks r f) (base start finish : Cursor X)
    (direction : Bool) (remaining : PathCounter X) {n : ℕ}
    (path : Walk (stepOK r f) start n finish) (h : n ≤ remaining.val) :
    ∃ (choices : List (WalkChoice X)) (left : PathCounter X),
      choices.length ≤ n ∧ remaining.val-n ≤ left.val ∧
        checks.run (.walking base start remaining direction) choices =
          .walking base finish left direction := by
  induction path with
  | start => exact ⟨[],remaining,le_rfl,by omega,rfl⟩
  | stay _ ih =>
    obtain ⟨cs,left,hlen,hleft,hr⟩ := ih (by omega)
    exact ⟨cs,left,by omega,by omega,hr⟩
  | @step n here next _ edge ih =>
    obtain ⟨cs,left,hlen,hleft,hr⟩ := ih (by omega)
    have hpos : 0 < left.val := by omega
    let l : PathCounter X := ⟨left.val-1,by have := left.isLt; omega⟩
    refine ⟨cs ++ [.next next],l,?_,by change remaining.val-(n+1) ≤ left.val-1; omega,?_⟩
    · simp [hlen]
    · rw [checks.run_append,hr]
      simp only [WalkChecks.run_cons,WalkChecks.run_nil,WalkChecks.feed,dif_pos hpos,
        (checks.edge_correct here next).mpr edge,if_true]

/-- A successful witness takes at most twice the edge fuel, one start
choice, and two stop choices. A padded `stay` step consumes no event. -/
theorem WalkChecks.complete (checks : WalkChecks r f) (h : guess r f) :
    ∃ choices : List (WalkChoice X), choices.length ≤ 2*checks.fuel.val+3 ∧
      (checks.run checks.initial choices).accepted = true := by
  by_cases hempty : checks.emptyOK = true
  · exact ⟨[],Nat.zero_le _,by simp [WalkChecks.initial,hempty,WalkState.accepted]⟩
  · rcases h with he | ⟨u,hu,hforth,hback⟩
    · exact (hempty (checks.empty_correct.mpr he)).elim
    · rw [← checks.fuel_correct] at hforth hback
      obtain ⟨a,ma,ha,_,ea⟩ := replayWalk checks u u (other u) false checks.fuel hforth le_rfl
      obtain ⟨b,mb,hb,_,eb⟩ := replayWalk checks u (other u) u true checks.fuel hback le_rfl
      refine ⟨.start u :: (a ++ (.stop :: (b ++ [.stop]))),?_ ,?_⟩
      · simp only [List.length_cons,List.length_append,List.length_nil]
        omega
      · have init : checks.initial = .await := by simp [WalkChecks.initial,hempty]
        rw [init,WalkChecks.run_cons]
        have start : checks.feed .await (.start u) = .walking u u checks.fuel false := by
          simp [WalkChecks.feed,(checks.start_correct u).mpr hu]
        rw [start,WalkChecks.run_append,ea,WalkChecks.run_cons]
        have firstStop : checks.feed (.walking u (other u) ma false) .stop =
            .walking u (other u) checks.fuel true := by simp [WalkChecks.feed]
        rw [firstStop,WalkChecks.run_append,eb,WalkChecks.run_cons,WalkChecks.run_nil]
        simp [WalkChecks.feed,WalkState.accepted]

theorem WalkChecks.accepts_iff (checks : WalkChecks r f) :
    (∃ choices : List (WalkChoice X),
      (checks.run checks.initial choices).accepted = true) ↔ guess r f :=
  ⟨fun ⟨cs,h⟩ => checks.sound cs h,fun h => by
    obtain ⟨cs,_,hs⟩ := checks.complete h
    exact ⟨cs,hs⟩⟩

theorem WalkChecks.accepts_bounded_iff (checks : WalkChecks r f) :
    (∃ choices : List (WalkChoice X), choices.length ≤ 4*(domain r f).card+3 ∧
      (checks.run checks.initial choices).accepted = true) ↔ guess r f := by
  refine ⟨fun ⟨cs,_,h⟩ => checks.sound cs h,fun h => ?_⟩
  obtain ⟨cs,hl,hs⟩ := checks.complete h
  rw [checks.fuel_correct] at hl
  exact ⟨cs,by omega,hs⟩

theorem WalkChecks.refutes_iff (hc : Clean X D) (checks : WalkChecks r f) :
    (∃ choices : List (WalkChoice X), choices.length ≤ 4*(domain r f).card+3 ∧
      (checks.run checks.initial choices).accepted = true) ↔
      Signed.Case.two.refute (domain r f) (constraints r f) :=
  checks.accepts_bounded_iff.trans (guess_correct hc r f)

end Grid.Scan
