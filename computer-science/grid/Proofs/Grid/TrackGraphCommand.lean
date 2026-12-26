import Grid.TrackGraphSeek
import Grid.TrackGraphStart

/-! Simulate exactly one selected work command and finish back at the
origin. The initial dispatch and the forced tail are kept separate. -/
namespace Grid.TrackGraph

open Closed
open LogGraph (headStep inputSymbol)
variable {r q choices W : ℕ}

def selected {x : List Bool} (s : State r q) (h : s.2.source.bits = x) (hW : 0 < W) :
    Picture r q x.length W :=
  view s.2 (.choose s.1 (atHead s.2.source) (allSaved s.2)) (inputAt s.2 h) ⟨0,hW⟩

variable (P : Program r q choices) (x : List Bool)

theorem select_exact (s : State r q) (h : s.2.source.bits = x) (hW : 0 < W) (v : Picture r q x.length W) :
    Picture.Step P x.get (selected s h hW) v ↔
      ∃ k c, P.transition s.1 (Program.read s.2) k = some c ∧
        (selected s h hW).apply (dispatch (Program.read s.2) (packed s.2 ⟨0,hW⟩) c) = some v := by
  rw [Picture.step_choice]
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | none => simp [Picture.optionStep,selected,view,micro,fixed] at ha
    | some k =>
      simp only [Picture.optionStep,selected,view,micro,observed_exact] at ha
      cases hd : P.transition s.1 (Program.read s.2) k with
      | none => simp [hd] at ha
      | some c => exact ⟨k,c,hd,by simpa [hd,selected,view] using ha⟩
  · rintro ⟨k,c,hc,hv⟩
    exact ⟨some k,by simpa [Picture.optionStep,selected,view,micro,observed_exact,hc] using hv⟩

theorem command_tail (s : State r q) (h : s.2.source.bits = x) (hW : 0 < W)
    (c : LocalCommand r q) (hpos : ∀ l, position (s.2.work l) < W)
    (hnext : ∀ l, position (((c.effect.run s.2).work l)) < W) :
    ∃ (v : Picture r q x.length W) (steps : ℕ),
      (selected s h hW).apply (dispatch (Program.read s.2) (packed s.2 ⟨0,hW⟩) c) = some v ∧
        Forces P x.get steps v (readyAt (Program.applyCommand s c)
          ((Program.effect_source_bits _ _).trans h) hW) := by
  let j : Fin W := ⟨0,hW⟩
  let i := inputAt s.2 h
  obtain ⟨k,e,a⟩ := c
  cases e with
  | stay =>
    refine ⟨view s.2 (.ready k) i j,0,(Picture.apply_exact ..).mpr ⟨rfl,rfl,rfl,?_⟩,.nil _⟩
    simp [selected,dispatch,view,j]
  | write l b =>
    obtain ⟨steps,hw⟩ := finish_write P x.get s.2 k l b i (hpos l) hW
    refine ⟨view s.2 (.seekWrite k l b) i j,steps,(Picture.apply_exact ..).mpr ⟨rfl,rfl,rfl,?_⟩,?_⟩
    · simp [selected,dispatch,view,j]
    · exact hw
  | move l d =>
    cases l with
    | input =>
      let t := (Effect.move (.input : Head r) d).run s.2
      let ht : t.source.bits = x := (Program.effect_source_bits _ _).trans h
      refine ⟨view t (.ready k) (inputAt t ht) j,0,(Picture.apply_exact ..).mpr ⟨?_,?_,rfl,?_⟩,.nil _⟩
      · rfl
      · have ht₀ : t.source = d.move s.2.source := rfl
        have HR : Program.read s.2 .input = s.2.source.symbol := rfl
        by_cases H : goes s.2.source.symbol d = true
        · cases d
          · have HH := left_position s.2.source H
            simp [selected,view,dispatch,HR,H,motion,headStep,inputAt,ht₀,Side.move]
            omega
          · have HH := right_position s.2.source H
            simp [selected,view,dispatch,HR,H,motion,headStep,inputAt,ht₀,Side.move,HH]
        · have hh : goes s.2.source.symbol d = false := Bool.eq_false_of_not_eq_true H
          simp [selected,view,dispatch,HR,hh,headStep,inputAt,ht₀,stopped _ _ hh]
      · change packed s.2 = Function.update (packed s.2) j (packed s.2 j)
        exact (update_here (packed s.2) j).symm
    | work l =>
      by_cases hg : goes (s.2.work l).symbol d = true
      · let b := match d with | .left => false | .right => true
        have hb : closedSide b = d := by cases d <;> rfl
        have hw : position ((closedSide b).move (s.2.work l)) < W := by
          rw [hb]
          simpa [Effect.run,Atom.next,Store.work_replace] using hnext l
        obtain ⟨steps,H⟩ := finish_move P x.get s.2 k l b i (hpos l) hw hW (hb.symm ▸ hg)
        refine ⟨view s.2 (.seekMove k l b) i j,steps,(Picture.apply_exact ..).mpr ⟨?_,rfl,rfl,?_⟩,?_⟩
        · simp [selected,view,dispatch,Program.read,Head.get,hg,b]
          rfl
        · simp [selected,view,dispatch,Program.read,Head.get,hg,j]
        · rw [hb] at H
          exact H
      · have hh : goes (s.2.work l).symbol d = false := Bool.eq_false_of_not_eq_true hg
        have hs : (Effect.move (.work l) d).run s.2 = s.2 := by
          change s.2.replace l (d.move (s.2.work l)) = s.2
          rw [stopped _ _ hh]
          exact Store.setHead_self s.2 (.work l)
        refine ⟨view s.2 (.ready k) i j,0,(Picture.apply_exact ..).mpr ⟨?_,rfl,rfl,?_⟩,?_⟩
        · simp [selected,view,dispatch,Program.read,Head.get,hh]
        · simp [selected,view,dispatch,Program.read,Head.get,hh,j]
        · simp [readyAt,Program.applyCommand,hs,i]
          exact .nil _

end Grid.TrackGraph
