import Grid.TrackGraphGather

/-! Read-only input is at positions one through length, with end
markers supplied by `LogGraph`. The work coordinate zero is the origin. -/
namespace Grid.TrackGraph

open Closed
open LogGraph (headStep inputSymbol)
variable {r q choices : ℕ}

def inputAt {x : List Bool} (s : Store r) (h : s.source.bits = x) : Fin (x.length+2) :=
  ⟨position s.source+1,by
    have H := position_le s.source
    rw [← Tape.size_bits,h] at H
    omega⟩

def readyAt {x : List Bool} {W : ℕ} (s : State r q) (h : s.2.source.bits = x) (hW : 0 < W) :
    Picture r q x.length W := view s.2 (.ready s.1) (inputAt s.2 h) ⟨0,hW⟩

variable (P : Program r q choices) (x : List Bool)

theorem boot (K : ℕ) {h : (P.startOn x).2.source.bits = x} {hW : 0 < span K x.length} :
    Forces P x.get 1 (Picture.start K x.length) (readyAt (P.startOn x) h hW) := by
  refine Forces.fixed_step (a:=⟨.ready P.start,Letter.first,.right,.stay⟩)
    (by simp [Picture.start,accepting]) (by simp [Picture.start,Picture.choosing]) rfl rfl ?_ rfl ?_
  · rfl
  · funext j
    by_cases H : j = ⟨0,hW⟩
    · subst j; simp [readyAt,Program.startOn,view,packed_start,Picture.start]
    · have hJ : j.val ≠ 0 := fun h => H (Fin.ext h)
      simp [readyAt,Program.startOn,view,packed_start,Picture.start,Function.update,H,hJ,Fin.ext_iff]

theorem prepare {W : ℕ} (s : State r q) (h : s.2.source.bits = x) (hW : 0 < W)
    (hpos : ∀ l, position (s.2.work l) < W) (hn : s.1 ∉ P.accepting) :
    ∃ steps, Forces P x.get steps (readyAt s h hW)
      (view s.2 (.choose s.1 (atHead s.2.source) (allSaved s.2)) (inputAt s.2 h) ⟨0,hW⟩) := by
  let j : Fin W := ⟨0,hW⟩
  let i := inputAt s.2 h
  let atLeft : Fin (x.length+2) := ⟨i.val-1,by have := i.isLt; omega⟩
  let b := (atHead s.2.source).1
  have he : atLeft.val = position s.2.source := by simp [atLeft,i,inputAt]
  have h₁ : Forces P x.get 1 (readyAt s h hW) (view s.2 (.look s.1) atLeft j) := by
    refine Forces.fixed_step (a:=⟨.look s.1,packed s.2 j,.left,.stay⟩)
      (by simpa [readyAt,view,accepting]) (by simp [readyAt,view,Picture.choosing]) rfl rfl ?_ rfl ?_
    · simp [headStep,readyAt,view,he,i,inputAt]
    · simp [readyAt,view,j]
  have h₂ : Forces P x.get 1 (view s.2 (.look s.1) atLeft j) (view s.2 (.beginScan s.1 b) i j) := by
    refine Forces.fixed_step (a:=⟨.beginScan s.1 b,packed s.2 j,.right,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl ?_ rfl ?_
    · simp [view,fixed,input_preview x _ atLeft he,b]
    · simp [headStep,view,he,i,inputAt]
    · simp [view]
  have h₃ : Forces P x.get 1 (view s.2 (.beginScan s.1 b) i j)
      (view s.2 (.scan s.1 (atHead s.2.source) (saved s.2 j.val)) i j) := by
    refine Forces.fixed_step (a:=⟨.scan s.1 (atHead s.2.source) (saved s.2 j.val),packed s.2 j,.stay,.stay⟩)
      (by simp [view,accepting]) (by simp [view,Picture.choosing]) ?_ rfl rfl rfl ?_
    · simp [view,fixed,input_visible x s.2.source h i rfl,b,j]
    · simp [view]
  obtain ⟨m,z,hm⟩ := gather P x.get s.2 s.1 i (atHead s.2.source) hpos W j (by simp [j])
  have h₄ := return_read P x.get s.2 s.1 i (atHead s.2.source) (allSaved s.2) z.val z.isLt hW
  exact ⟨_,h₁.append (h₂.append (h₃.append (hm.append h₄)))⟩

end Grid.TrackGraph
