import Grid.ScanWalkCore

namespace Grid.Scan
open Finset Implication
open Isolation (Term)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}
variable {r : Frame X D} {f : Family}

private theorem padWalk {A : Type} {R : A → A → Prop} {s v : A} {m n : ℕ}
    (h : Walk R s m v) (hm : m ≤ n) : Walk R s n v := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    by_cases hn : m ≤ n
    · exact .stay (ih hn)
    · have he : m = n+1 := by omega
      exact he ▸ h

/-- The used length is recoverable from the one bounded counter. The
first walk, once finished, is an invariant rather than saved data. -/
private def valid (checks : WalkChecks r f) : WalkState X → Prop
  | .await | .reject => True
  | .accept => guess r f
  | .walking start here remaining returning =>
    start.1.val ∈ domain r f ∧ remaining.val ≤ checks.fuel.val ∧
      if returning then
        Walk (stepOK r f) start checks.fuel.val (other start) ∧
        Walk (stepOK r f) (other start) (checks.fuel.val-remaining.val) here
      else Walk (stepOK r f) start (checks.fuel.val-remaining.val) here

private theorem valid_initial (checks : WalkChecks r f) :
    valid checks checks.initial := by
  unfold WalkChecks.initial
  split
  · exact Or.inl (checks.empty_correct.mp ‹_›)
  · trivial

private theorem valid_start (checks : WalkChecks r f) (u : Cursor X) :
    valid checks (checks.feed .await (.start u)) := by
  simp only [WalkChecks.feed]
  split
  · have hu := checks.start_correct u |>.mp ‹_›
    simp only [valid,Bool.false_eq_true,if_false,Nat.sub_self,true_and,le_refl]
    exact ⟨hu,.start⟩
  · trivial

private theorem valid_next (checks : WalkChecks r f) (u h v : Cursor X)
    (k : PathCounter X) (direction : Bool)
    (hs : valid checks (.walking u h k direction)) :
    valid checks (checks.feed (.walking u h k direction) (.next v)) := by
  simp only [WalkChecks.feed]
  split
  · rename_i hk
    split
    · rename_i edge
      obtain ⟨hu,hkl,hw⟩ := hs
      have es := (checks.edge_correct h v).mp edge
      have hlen : checks.fuel.val-(k.val-1) = checks.fuel.val-k.val+1 := by omega
      have hremain : k.val-1 ≤ checks.fuel.val := by omega
      refine ⟨hu,hremain,?_⟩
      change (if direction then _ ∧ Walk _ _ (checks.fuel.val-(k.val-1)) v
        else Walk _ _ (checks.fuel.val-(k.val-1)) v)
      rw [hlen]
      cases direction
      · exact .step hw es
      · exact ⟨hw.1,.step hw.2 es⟩
    · trivial
  · trivial

private theorem valid_stop (checks : WalkChecks r f) (u here : Cursor X)
    (k : PathCounter X) (direction : Bool)
    (hs : valid checks (.walking u here k direction)) :
    valid checks (checks.feed (.walking u here k direction) .stop) := by
  obtain ⟨hu,_hk,hw⟩ := hs
  have hn : checks.fuel.val-k.val ≤ checks.fuel.val := Nat.sub_le _ _
  cases direction
  · simp only [WalkChecks.feed,Bool.false_eq_true,if_false]
    split
    · rename_i he
      subst here
      change Walk (stepOK r f) u (checks.fuel.val-k.val) (other u) at hw
      have hp := padWalk hw hn
      simp only [valid,if_true,Nat.sub_self,le_refl,true_and]
      exact ⟨hu,hp,.start⟩
    · trivial
  · simp only [WalkChecks.feed,if_true]
    split
    · rename_i he
      subst here
      change Walk (stepOK r f) u checks.fuel.val (other u) ∧
        Walk (stepOK r f) (other u) (checks.fuel.val-k.val) u at hw
      have hb := padWalk hw.2 hn
      have hf := hw.1
      rw [checks.fuel_correct] at hf hb
      exact Or.inr ⟨u,hu,hf,hb⟩
    · trivial

private theorem valid_feed (checks : WalkChecks r f) (s : WalkState X) (c : WalkChoice X)
    (hs : valid checks s) : valid checks (checks.feed s c) := by
  cases s with
  | await => cases c with
    | start u => exact valid_start checks u
    | next _ | stop => trivial
  | accept => exact hs
  | reject => cases c <;> trivial
  | walking u h k d => cases c with
    | start _ => trivial
    | next v => exact valid_next checks u h v k d hs
    | stop => exact valid_stop checks u h k d hs

private theorem valid_run (checks : WalkChecks r f) (s : WalkState X)
    (choices : List (WalkChoice X)) (hs : valid checks s) :
    valid checks (checks.run s choices) := by
  induction choices generalizing s with
  | nil => exact hs
  | cons c _cs ih => exact ih _ (valid_feed checks s c hs)

theorem WalkChecks.sound (checks : WalkChecks r f) (choices : List (WalkChoice X))
    (h : (checks.run checks.initial choices).accepted = true) : guess r f := by
  have hs := valid_run checks checks.initial choices (valid_initial checks)
  cases hv : checks.run checks.initial choices <;>
    rw [hv] at h hs <;> first | exact hs | contradiction

end Grid.Scan
