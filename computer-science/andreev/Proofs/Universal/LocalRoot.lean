import ReadPanel

namespace Andreev.Bit

variable {s d : ℕ}

def rootRule (s : ℕ) (r : SiteRecord d) (y : SiteView d) (j : Fin (portWidth d)) : Prop :=
  localSignal r (Lane.root j) false =
    rootSource (fun _ : Fin s => localInput y) (fun _ => localOp y)
      (fun i => localSignal r (Lane.root i) true) j

theorem root_cell (j : Fin (portWidth d)) :
    (Lane.root j).cell = rootSite d (j.val / 4) := by
  simp [Lane.root, Lane.cell, rootSite]

theorem observed_input (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (big : 2*s < 2^d) (i : Fin s) :
    localInput (observed z x p (rootSite d i.val)) = (p.program s).read x i := by
  change xor (privateInput x (rootSite d i.val)) ((p.program s).flip i) = _
  rw [privateInput_at big x i, RootProgram.read]

theorem rootRule_iff (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (big : 2*s < 2^d) (j : Fin (portWidth d)) :
    let a := Lane.root j
    rootRule s (z a.cell) (observed z x p a.cell) j ↔
      laneTop (readSignal z false) j =
        rootSource ((p.program s).read x) (p.program s).op (laneTop (readSignal z true)) j := by
  dsimp only [rootRule]
  have sameReturn (i : Fin (portWidth d)) (block : i.val / 4 = j.val / 4) :
      localSignal (z (Lane.root j).cell) (Lane.root i) true =
        laneTop (readSignal z true) i := by
    have same : (Lane.root j).cell = (Lane.root i).cell := by
      rw [root_cell, root_cell, block]
    rw [same]
    rfl
  change (laneTop (readSignal z false) j = _) ↔ _
  suffices eq :
      rootSource (fun _ : Fin s => localInput (observed z x p (Lane.root j).cell))
          (fun _ => localOp (observed z x p (Lane.root j).cell))
          (fun i => localSignal (z (Lane.root j).cell) (Lane.root i) true) j =
        rootSource ((p.program s).read x) (p.program s).op (laneTop (readSignal z true)) j by
    rw [eq]
  unfold rootSource
  split
  · rename_i data
    have input := observed_input z x p big ⟨j.val / 4, data⟩
    rw [root_cell]
    exact congrArg (fun b => if j.val % 4 = 0 then b else false) input
  · split
    · exact sameReturn j rfl
    · split
      · have op : localOp (observed z x p (Lane.root j).cell) =
            (p.program s).op (j.val / 4) := by
          rw [root_cell]
          funext a b
          simp only [localOp, observed, signalPanel, Bool.false_xor, Panel.program]
        dsimp only
        rw [op, sameReturn _ (by dsimp; omega), sameReturn _ (by dsimp; omega)]
      · rfl

end Andreev.Bit

#print axioms Andreev.Bit.rootRule
#print axioms Andreev.Bit.root_cell
#print axioms Andreev.Bit.observed_input
#print axioms Andreev.Bit.rootRule_iff
