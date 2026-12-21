import BranchRules
import EndRules

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

theorem SiteTime.allLeaves (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ (v : ℕ) (vt : v < 2^(d i - 0))
      (j : Fin (portWidth 0)), (atLane (Nat.zero_le (d i)) vt j).cell = a i →
      Andreev.Bit.leafRule (r i) (y i) vt j)]) := by
  refine WordTime.forallBelow _ (t.layout.pathCount (fun i => Nat.zero_le (d i))
    (WordTime.fixed x (marks 0))) ?_
  intro J B _ w f v vt env vs
  have u := t.pull f env
  refine WordTime.forallIndex (e := fun _ => Numbering.fin (portWidth 0)) _
    (WordTime.fixed w _) ?_
  intro K C _ z g j env' js
  have h := u.pull g env'
  have path := env'.trans (vs.reindex g)
  have lane := h.layout.atPort (fun k => Nat.zero_le (d (f (g k))))
    (fun k => vt (g k)) (WordTime.fixed z (marks 0)) path js
  exact (h.here lane).implies (h.leafRule (fun k => vt (g k)) path js)

theorem SiteTime.allRoots (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ j : Fin (portWidth (d i)),
      (Lane.root j).cell = a i → Andreev.Bit.rootRule (s i) (r i) (y i) j)]) := by
  refine WordTime.forallIndex (e := fun i => Numbering.fin (portWidth (d i))) _
    t.layout.width ?_
  intro J B _ w f j env js
  have u := t.pull f env
  exact (u.here (u.layout.root j js)).implies (u.rootRule js)

/-- No other site, circuit or program table is supplied to the local test. -/
theorem SiteTime.check (t : SiteTime x s d a r y) (big : ∀ i, 2*s i < 2^d i) :
    WordTime x (fun i => [truthBit (SiteRule (big i) (a i) (r i) (y i))]) := by
  have tests := t.allBlanks.truthAnd (t.allLeaves.truthAnd
    (t.allNodes.truthAnd (t.allSends.truthAnd
      (t.allRoots.truthAnd ((t.outputTest big).truthAnd t.allPads)))))
  refine tests.congr (fun _ => rfl) ?_
  intro i
  congr 1
  apply congrArg truthBit
  apply propext
  constructor
  · rintro ⟨b,l,n,u,v,o,p⟩
    exact ⟨b,l,n,u,v,o,p⟩
  · intro h
    exact ⟨h.blanks,h.leaf,h.node,h.send,h.top,h.output,h.pad⟩

#print axioms SiteTime.allLeaves
#print axioms SiteTime.allRoots
#print axioms SiteTime.check

end Andreev.Bit
