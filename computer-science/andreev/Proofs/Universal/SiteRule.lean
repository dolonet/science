import LocalReturn
import LocalSend
import LocalRoot

namespace Andreev.Bit

variable {s d : ℕ}

/-- The predicate sees its address, the local record and the observed bits.
The program and the other records are absent from its arguments. -/
structure SiteRule (big : 2*s < 2^d) (a : PackSite d) (r : SiteRecord d) (y : SiteView d) : Prop where
  blanks : ∀ q : PackIndex d, d < q.1.val * 64 + a.2.val → ∀ t, r q t = false
  leaf : ∀ (v : ℕ) (vt : v < 2^(d-0)) (j : Fin (portWidth 0)),
    (atLane (Nat.zero_le d) vt j).cell = a → leafRule r y vt j
  node : ∀ (h : ℕ) (ht : h+1 ≤ d) (v : ℕ) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1))),
    (atLane ht vt j).cell = a → nodeRule r y ht vt j
  send : ∀ (h : ℕ) (ht : h+1 ≤ d) (v : ℕ) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)), (parentPort ht vt b j).cell = a → sendRule r y ht vt b j
  top : ∀ j : Fin (portWidth d), (Lane.root j).cell = a → rootRule s r y j
  output : (Lane.root (rootOutput big)).cell = a →
    localSignal r (Lane.root (rootOutput big)) false = true
  pad : ∀ i : Fin s, rootSite d i.val = a → localOp y false false = true → localInput y = false

theorem siteRule_iff (big : 2*s < 2^d) (z : Records d) (x : Fin s → Bool) (p : Panel d) :
    (∀ a, SiteRule big a (z a) (observed z x p a)) ↔ ValidRecords (p.program s) big x z := by
  constructor
  · intro test
    refine ⟨fun a => (test a).blanks, ⟨?_,⟨?_,?_⟩,?_⟩,?_,?_⟩
    · intro h ht v vt b
      funext j
      exact (sendRule_iff z x p ht vt b j).mp ((test _).send h ht v vt b j rfl)
    · intro v vt j
      exact (leafRule_iff z x p vt j).mp ((test _).leaf v vt j rfl)
    · intro h ht v vt j
      exact (nodeRule_iff z x p ht vt j).mp ((test _).node h ht v vt j rfl)
    · intro j
      exact (rootRule_iff z x p big j).mp ((test _).top j rfl)
    · exact (test _).output rfl
    · intro i pad
      rw [← observed_input z x p big i]
      apply (test _).pad i rfl
      simpa only [localOp,observed,signalPanel,Bool.false_xor] using pad
  · rintro ⟨blanks,wire,output,pad⟩ a
    refine ⟨blanks a,?_,?_,?_,?_,?_,?_⟩
    · rintro v vt j rfl
      exact (leafRule_iff z x p vt j).mpr (wire.up.leaf v vt j)
    · rintro h ht v vt j rfl
      exact (nodeRule_iff z x p ht vt j).mpr (wire.up.node h ht v vt j)
    · rintro h ht v vt b j rfl
      exact (sendRule_iff z x p ht vt b j).mpr (congrFun (wire.down h ht v vt b) j)
    · rintro j rfl
      exact (rootRule_iff z x p big j).mpr (wire.top j)
    · rintro rfl
      exact output
    · rintro i rfl bit
      rw [observed_input z x p big i]
      apply pad i
      simpa only [localOp,observed,signalPanel,Bool.false_xor] using bit

#print axioms siteRule_iff

end Andreev.Bit
