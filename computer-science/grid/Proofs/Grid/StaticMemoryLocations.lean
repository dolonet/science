import Grid.StaticBinaryDecision
import Grid.GuardRunFrame

/-! Prefixes of an actual static instruction lookup, including a failed
lookup and the return branch. The reversed path is a view of one
bounded stack, and each successful prefix has its real named environment. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge
open Dispatch (Control Stack Machine depth pack pack_spec bitsPerWord)
variable {a b d B m t : ℕ}

def controlStack : Control B → Stack B
  | .enter r | .ret r _ => r

@[simp] theorem controlStack_length (c : Control B) : (controlStack c).length = depth c := by
  cases c <;> rfl

def replayPrefix (A : Input B d m t) (q : Focus m t) (r : Stack B) (j : ℕ) :=
  replay A (some q) (r.reverse.take j)

theorem replayPrefix_resume (A : Input B d m t) (q : Focus m t) (r : Stack B) (j : ℕ) :
    replay A (replayPrefix A q r j) (r.reverse.drop j) = Run.locate A q r := by
  unfold replayPrefix replay Run.locate
  rw [← List.foldl_append,List.take_append_drop]
  rfl

theorem replayPrefix_locate (A : Input B d m t) (q : Focus m t) (r : Stack B) (j : ℕ) :
    replayPrefix A q r j = Run.locate A q (r.reverse.take j).reverse := by
  simp only [replayPrefix,Run.locate,List.reverse_reverse]

theorem replayPrefix_names (A : Input B d m t) (q z : Focus m t) (r : Stack B) (j : ℕ)
    (h : replayPrefix A q r j = some z) : names z ≤ names q+min j r.length := by
  rw [replayPrefix_locate] at h
  have H := (locate_names A q _ z h).1
  simpa only [List.length_take,List.length_reverse] using H

def activeFocus (A : Input B d m t) (q : Focus m t) : Control B → ℕ → Option (Focus m t)
  | .enter r,j => replayPrefix A q r j
  | .ret _ _,_ => none

def activeEnv (B : ℕ) (u : Option (Focus m t)) : List Bool :=
  (u.map (fun q => envBits B q.env)).getD []

theorem activeEnv_bound (A : Input B d m t) (q : Focus m t) (c : Control B) (j : ℕ) :
    (activeEnv B (activeFocus A q c j)).length ≤ (names q+depth c)*bitsPerWord B := by
  cases c with
  | ret r x => exact Nat.zero_le _
  | enter r =>
    cases h : replayPrefix A q r j with
    | none =>
      change (activeEnv B (replayPrefix A q r j)).length ≤ _
      rw [h]
      exact Nat.zero_le _
    | some z =>
      change (activeEnv B (replayPrefix A q r j)).length ≤ _
      rw [h]
      change (envBits B z.env).length ≤ (names q+r.length)*bitsPerWord B
      rw [(envBits_layout z.env A.cells A.terms).1]
      exact Nat.mul_le_mul_right _ ((replayPrefix_names A q z r j h).trans
        (Nat.add_le_add_left (min_le_right ..) _))

def controllerFrame (A : Input B d m t) (q : Focus m t) (c : Control B) (j : ℕ) : List Bool :=
  envBits B q.env ++ activeEnv B (activeFocus A q c j) ++ pack c ++ walkBits (controlStack c)

theorem controllerFrame_bound (A : Input B d m t) (q : Focus m t) (c : Control B) (j : ℕ)
    (h : depth c ≤ height q.script) :
    (controllerFrame A q c j).length ≤ frameWords q*bitsPerWord B := by
  have ha := activeEnv_bound A q c j
  simp only [controllerFrame,List.length_append,(envBits_layout q.env A.cells A.terms).1,
    (pack_spec c).1,(walkBits_layout (controlStack c)).1,controlStack_length]
  change names q*bitsPerWord B + (activeEnv B (activeFocus A q c j)).length +
    (depth c+1)*bitsPerWord B+depth c*bitsPerWord B ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ha _) _) _).trans
  simp only [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by unfold frameWords; omega)

theorem controllerFrame_log (A : Input B d m t) (q : Focus m t) (c : Control B) (j : ℕ)
    (h : depth c ≤ height q.script) (hB : B ≤ A.bits.length) :
    (controllerFrame A q c j).length ≤ 3*frameWords q*(A.bits.length+2).size := by
  rw [mul_comm 3,mul_assoc]
  exact (controllerFrame_bound A q c j h).trans (Nat.mul_le_mul_left _ (bitsPerWord_log _ _ hB))

theorem outer_frame (A : Input B d m t) (ht : TrueInput A) (P : File) (w : List Bool) (i j : ℕ) :
    (controllerFrame A (first P.root) (prefixCost A P w i).value.1 j).length ≤
      (9*height P.root+3)*(A.bits.length+2).size := by
  have H := controllerFrame_log A (first P.root) (prefixCost A P w i).value.1 j
    (outer_stack A P w i) ht.1
  exact H.trans_eq (by
    have he : frameWords (first (m:=m) (t:=t) P.root) = 2*0+3*height P.root+1 := rfl
    rw [he]; ring)

theorem inner_frame (A : Input B d m t) (ht : TrueInput A) (p : Script 0 0) (s : Stack B)
    (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n k : ℕ)
    (h : Run.locate A (first p) s = some (Focus.start u (.consult r l))) :
    (controllerFrame A (second u r l j) (job A u.asSub r l j n).value.1 k).length ≤
      (9*width calls p+3)*(A.bits.length+2).size := by
  let q := second u r l j
  let c := (job A u.asSub r l j n).value.1
  have hh : depth c ≤ height q.script := by
    dsimp only [c]
    rw [job_eq,localRun,early_eq]
    exact drive_bound A _ _ _ (defaultOracle_agrees _) q n []
  have he := reached A p s u r l j h
  have hw : 3*frameWords q ≤ 9*width calls p+3 := by
    change 3*(2*names q+3*height q.script+1) ≤ _
    change names q+height q.script+width noneDue q.script ≤ width calls p at he
    omega
  exact (controllerFrame_log A q c k hh ht.1).trans (Nat.mul_le_mul_right _ hw)

theorem both_prefix_frames (A : Input B d m t) (ht : TrueInput A) (P : File) (w : List Bool) (i j : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (a' : Direct.Job m) (n k : ℕ)
    (h : Run.locate A (first P.root) s = some (Focus.start u (.consult r l))) :
    (controllerFrame A (first P.root) (prefixCost A P w i).value.1 j).length +
      (controllerFrame A (second u r l a') (job A u.asSub r l a' n).value.1 k).length ≤
        (9*sizeCode P.root+6)*(A.bits.length+2).size := by
  apply (Nat.add_le_add (outer_frame A ht P w i j) (inner_frame A ht P.root s u r l a' n k h)).trans_eq
  unfold sizeCode
  ring

end Grid.Physical.Static.Memory
