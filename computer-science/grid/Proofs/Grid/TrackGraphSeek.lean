import Grid.TrackGraphGather
import Grid.TrackGraphPatch

/-! Return to the leftmost work cell or locate the unique marker of
one specified work track. Both passes move only the physical head. -/
namespace Grid.TrackGraph

open Closed
variable {r q choices n W : ℕ}
variable (P : Program r q choices) (x : Source n)

theorem return_ready (s : Store r) (k : Fin q) (i : Fin (n+2))
    (j : ℕ) (hj : j < W) (hW : 0 < W) :
    Forces P x (j+1) (view s (.returnReady k) i ⟨j,hj⟩)
      (view s (.ready k) i ⟨0,hW⟩) := by
  induction j with
  | zero =>
    refine Forces.fixed_step (a:=⟨.ready k,packed s ⟨0,hW⟩,.stay,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [view,fixed]
    · simp [view]
  | succ j ih =>
    have hs : Forces P x 1 (view s (.returnReady k) i ⟨j+1,hj⟩)
        (view s (.returnReady k) i ⟨j,by omega⟩) := by
      refine Forces.fixed_step (a:=⟨.returnReady k,packed s ⟨j+1,hj⟩,.stay,.left⟩)
        (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
      · simp [view,fixed]
      · simp [view]
    have h := hs.append (ih (by omega))
    rwa [show 1+(j+1) = j+1+1 by omega] at h

inductive Seek (r q : ℕ)
  | write (k : Fin q) (l : Fin r) (b : Bool)
  | move (k : Fin q) (l : Fin r) (right : Bool)

namespace Seek

def control : Seek r q → Control r q
  | .write k l b => .seekWrite k l b
  | .move k l b => .seekMove k l b

def track : Seek r q → Fin r
  | .write _ l _ | .move _ l _ => l

theorem seek (z : Seek r q) (s : Store r) (i : Fin (n+2)) (p : Fin W)
    (hp : p.val = position (s.work z.track)) (d : ℕ) (j : Fin W) (hj : j.val+d = p.val) :
    Forces P x d (view s z.control i j) (view s z.control i p) := by
  induction d generalizing j with
  | zero =>
    have he : j = p := Fin.ext (by omega)
    subst j
    exact .nil _
  | succ d ih =>
    have h : j.val+1 < W := by have := p.isLt; omega
    let j' : Fin W := ⟨j.val+1,h⟩
    have hn' : j.val ≠ position (s.work z.track) := by omega
    have hs : Forces P x 1 (view s z.control i j) (view s z.control i j') := by
      refine Forces.fixed_step (a:=⟨z.control,packed s j,.stay,.right⟩)
        (by cases z <;> simp [view,control,accepting])
        (by cases z <;> simp [view,control,Picture.choosing]) ?_ rfl rfl rfl ?_
      · cases z <;> simp_all [view,control,fixed,track]
      · simp [view]
    rw [show d+1 = 1+d by omega]
    exact hs.append (ih j' (by dsimp [j']; omega))

end Seek

theorem finish_write (s : Store r) (k : Fin q) (l : Fin r) (b : Bool)
    (i : Fin (n+2)) (h : position (s.work l) < W) (hW : 0 < W) :
    ∃ steps, Forces P x steps (view s (.seekWrite k l b) i ⟨0,hW⟩)
      (view (written s l b) (.ready k) i ⟨0,hW⟩) := by
  let p : Fin W := ⟨position (s.work l),h⟩
  have hs := Seek.seek P x (.write k l b) s i p rfl p.val ⟨0,hW⟩ (Nat.zero_add _)
  have hw : Forces P x 1 (view s (.seekWrite k l b) i p)
      (view (written s l b) (.returnReady k) i p) := by
    refine Forces.fixed_step (a:=⟨.returnReady k,(packed s p).digit l b,.stay,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [view,fixed,p]
    · exact (packed_write s l b p rfl).symm
  exact ⟨_,hs.append (hw.append (return_ready P x _ k i p.val p.isLt hW))⟩

theorem finish_move (s : Store r) (k : Fin q) (l : Fin r) (b : Bool)
    (i : Fin (n+2)) (h : position (s.work l) < W)
    (h' : position ((closedSide b).move (s.work l)) < W) (hW : 0 < W)
    (hg : goes (s.work l).symbol (closedSide b) = true) :
    ∃ steps, Forces P x steps (view s (.seekMove k l b) i ⟨0,hW⟩)
      (view (moved s l (closedSide b)) (.ready k) i ⟨0,hW⟩) := by
  let p : Fin W := ⟨position (s.work l),h⟩
  let j : Fin W := ⟨position ((closedSide b).move (s.work l)),h'⟩
  let temporary := Function.update (packed s) p ((packed s p).mark l false)
  have hz : j ≠ p := by
    intro H
    have he := congrArg Fin.val H
    cases b
    · have hL := left_position (s.work l) hg
      change position (s.work l).leftStep = position (s.work l) at he
      omega
    · have hR := right_position (s.work l) hg
      change position (s.work l).rightStep = position (s.work l) at he
      omega
  have hs := Seek.seek P x (.move k l b) s i p rfl p.val ⟨0,hW⟩ (Nat.zero_add _)
  have hm : Forces P x 1 (view s (.seekMove k l b) i p) ⟨.place k l,i,j,temporary⟩ := by
    refine Forces.fixed_step (a:=⟨.place k l,(packed s p).mark l false,.stay,motion b⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl ?_ rfl
    · simp [view,fixed,p]
    · cases b
      · exact left_position (s.work l) hg
      · exact right_position (s.work l) hg
  have hp : Forces P x 1 (⟨.place k l,i,j,temporary⟩ : Picture r q n W)
      (view (moved s l (closedSide b)) (.returnReady k) i j) := by
    refine Forces.fixed_step (a:=⟨.returnReady k,(packed s j).mark l true,.stay,.stay⟩)
      (by simp [accepting]) (by simp [Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [fixed,temporary,Function.update_noteq hz]
    · exact (packed_move s l (closedSide b) p j rfl rfl).symm
  exact ⟨_,hs.append (hm.append (hp.append (return_ready P x _ k i j.val j.isLt hW)))⟩

end Grid.TrackGraph
