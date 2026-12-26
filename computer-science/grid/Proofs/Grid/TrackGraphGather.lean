import Grid.TrackGraphSteps
import Grid.TrackGraphTape

/-! Scan the work-head markers with a single cursor. The only remembered
items are one scanned symbol per track, all in finite control. -/
namespace Grid.TrackGraph

open Closed
open LogGraph (headStep inputSymbol)
variable {r q choices n W : ℕ}

def saved (s : Store r) (j : ℕ) : Saved r :=
  fun i => if position (s.work i) < j then some (atHead (s.work i)) else none

def allSaved (s : Store r) : Saved r := fun i => some (atHead (s.work i))

@[simp] theorem saved_zero (s : Store r) : saved s 0 = fun _ => none := by
  funext i; simp [saved]

theorem collect_packed (s : Store r) (j : Fin W) :
    collect (packed s j) (saved s j.val) = saved s (j.val+1) := by
  funext i
  by_cases h : j.val = position (s.work i)
  · simp [collect,packed,saved,atHead,h]
  · have H : position (s.work i) < j.val+1 ↔ position (s.work i) < j.val := by omega
    simp [collect,saved,h,H]

theorem filled_saved (s : Store r) (j : ℕ) :
    filled (saved s j) = true ↔ ∀ i, position (s.work i) < j := by
  simp [filled,saved,apply_ite Option.isSome]

theorem saved_eq (s : Store r) (j : ℕ) (h : ∀ i, position (s.work i) < j) :
    saved s j = allSaved s := by
  funext i; simp [saved,allSaved,h]

theorem observed_exact (s : Store r) :
    observed (atHead s.source) (allSaved s) = Program.read s := by
  funext j
  cases j <;> simp [observed,allSaved,Program.read,Head.get,atHead_exact]

def view (s : Store r) (p : Control r q) (i : Fin (n+2)) (j : Fin W) : Picture r q n W :=
  ⟨p,i,j,packed s⟩

namespace Forces
variable {P : Program r q choices} {x : Source n} {v u : Picture r q n W}

theorem fixed_step (hn : ¬accepting P v.control) (hf : ¬Picture.choosing v.control)
    (ha : fixed P v.control (inputSymbol x v.inputHead) (v.tape v.workHead) = some a)
    (hc : u.control = a.next) (hi : headStep a.inputMove v.inputHead u.inputHead)
    (hj : headStep a.workMove v.workHead u.workHead)
    (ht : u.tape = Function.update v.tape v.workHead a.write) : Forces P x 1 v u := by
  exact one hn (Picture.unique_of_fixed P x hf ha ((Picture.apply_exact ..).mpr ⟨hc,hi,hj,ht⟩))

end Forces

@[simp] theorem update_here {α β : Type} [DecidableEq α] (f : α → β) (i : α) :
    Function.update f i (f i) = f := by
  funext j
  by_cases h : j = i <;> simp [Function.update,h]

variable (P : Program r q choices) (x : Source n)

theorem gather (s : Store r) (k : Fin q) (i : Fin (n+2)) (seen : Seen)
    (h : ∀ l, position (s.work l) < W) (fuel : ℕ) (j : Fin W) (hj : W ≤ j.val+fuel+1) :
    ∃ (steps : ℕ) (z : Fin W), Forces P x steps (view s (.scan k seen (saved s j.val)) i j)
      (view s (.returnRead k seen (allSaved s)) i z) := by
  have run (j : Fin W) (hf : filled (saved s (j.val+1)) = true) :
      Forces P x 1 (view s (.scan k seen (saved s j.val)) i j)
        (view s (.returnRead k seen (allSaved s)) i j) := by
    have H := saved_eq s (j.val+1) ((filled_saved ..).mp hf)
    refine Forces.fixed_step (a:=⟨.returnRead k seen (allSaved s),packed s j,.stay,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [view,fixed,collect_packed,hf,H,filled,allSaved]
    · simp [view]
  induction fuel generalizing j with
  | zero =>
    exact ⟨1,j,run j ((filled_saved ..).mpr (fun l => by have := h l; omega))⟩
  | succ fuel ih =>
    by_cases H : filled (saved s (j.val+1)) = true
    · exact ⟨1,j,run j H⟩
    · have J : j.val+1 < W := by
        by_contra hn
        exact H ((filled_saved ..).mpr (fun l => by have := h l; omega))
      let j' : Fin W := ⟨j.val+1,J⟩
      obtain ⟨m,z,hm⟩ := ih j' (by dsimp [j']; omega)
      have hStep : Forces P x 1 (view s (.scan k seen (saved s j.val)) i j)
          (view s (.scan k seen (saved s (j.val+1))) i j') := by
        refine Forces.fixed_step (a:=⟨.scan k seen (saved s (j.val+1)),packed s j,.stay,.right⟩)
          (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
        · simp [view,fixed,collect_packed,H]
        · simp [view]
      exact ⟨1+m,z,hStep.append hm⟩

theorem return_read (s : Store r) (k : Fin q) (i : Fin (n+2)) (seen : Seen) (v : Saved r)
    (j : ℕ) (hj : j < W) (hW : 0 < W) :
    Forces P x (j+1) (view s (.returnRead k seen v) i ⟨j,hj⟩)
      (view s (.choose k seen v) i ⟨0,hW⟩) := by
  induction j with
  | zero =>
    refine Forces.fixed_step (a:=⟨.choose k seen v,packed s ⟨0,hW⟩,.stay,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [view,fixed]
    · simp [view]
  | succ j ih =>
    have hs : Forces P x 1 (view s (.returnRead k seen v) i ⟨j+1,hj⟩)
        (view s (.returnRead k seen v) i ⟨j,by omega⟩) := by
      refine Forces.fixed_step (a:=⟨.returnRead k seen v,packed s ⟨j+1,hj⟩,.stay,.left⟩)
        (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
      · simp [view,fixed]
      · simp [view]
    have h := hs.append (ih (by omega))
    rwa [show 1+(j+1) = j+1+1 by omega] at h

end Grid.TrackGraph
