import TruthLoops
import TopRuleTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

theorem SiteTime.allBlanks (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ q : PackIndex (d i),
      d i < q.1.val * 64 + (a i).2.val → ∀ b, r i q b = false)]) := by
  refine WordTime.forallIndex _ t.layout.placeSize ?_
  intro J B _ w f q env arg
  have u := t.pull f env
  have slot := ValueTime.fst arg (WordTime.fixed w (marks 4))
  have residue := ValueTime.snd u.site (WordTime.fixed w (marks 64))
  have level : WordTime w (fun j => marks ((q j).1.val * 64 + (a (f j)).2.val)) :=
    (WordTime.mul slot (WordTime.fixed w (marks 64))).add residue
  refine (u.layout.depth.lt level).ofDecide.implies (WordTime.forallBool _ ?_)
  intro b
  have two : SizeTime w (fun _ => Numbering.bool) := WordTime.fixed w _
  have flag : ValueTime w (fun _ => Numbering.bool) (fun _ => b) := WordTime.fixed w _
  exact ((u.own.apply two (arg.pair flag two)).toSymbol).sameBit (WordTime.fixed w [false])

theorem SiteTime.allPads (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ j : Fin (s i), rootSite (d i) j.val = a i →
      localOp (y i) false false = true → localInput (y i) = false)]) := by
  have pad := WordTime.forallBelow
    (fun i k _ => rootSite (d i) k = a i →
      localOp (y i) false false = true → localInput (y i) = false) t.layout.bound (by
        intro J B _ w f k _ env arg
        have u := t.pull f env
        have block : ValueTime w (fun j => Numbering.fin (2^d (f j)))
            (fun j => (rootSite (d (f j)) (k j)).1) := by
          simpa [ValueTime, Numbering.rank, Numbering.fin, rootSite, blockWord] using
            u.layout.depth.reverseBlock arg u.layout.blocks
        have residue : ValueTime w (fun _ => Numbering.fin 64) (fun _ => 0) :=
          WordTime.fixed w (marks 0)
        have site : ValueTime w (fun j => siteNumber (d (f j)))
            (fun j => rootSite (d (f j)) (k j)) :=
          block.pair residue (WordTime.fixed w (marks 64))
        exact (site.eq u.site).implies
          (((u.op false false).sameBit (WordTime.fixed w [true])).implies
            (u.input.sameBit (WordTime.fixed w [false]))))
  simpa only [Fin.forall_iff] using pad

theorem SiteTime.outputTest (t : SiteTime x s d a r y) (big : ∀ i, 2*s i < 2^d i) :
    WordTime x (fun i => [truthBit ((Lane.root (rootOutput (big i))).cell = a i →
      localSignal (r i) (Lane.root (rootOutput (big i))) false = true)]) := by
  have pos : WordTime x (fun i => marks (rootOutput (big i)).val) :=
    (((WordTime.fixed x (marks 8)).mul t.layout.bound).add
      (WordTime.fixed x (marks 2))).congr (fun _ => rfl) (fun i => by
        change marks (8 * s i + 2) = marks (4 * (2 * s i) + 2)
        rw [← Nat.mul_assoc])
  have lane := t.layout.root (fun i => rootOutput (big i)) pos
  exact (t.here lane).implies ((t.signal lane false).sameBit (WordTime.fixed x [true]))

#print axioms Andreev.Bit.SiteTime.allBlanks
#print axioms Andreev.Bit.SiteTime.allPads
#print axioms Andreev.Bit.SiteTime.outputTest

end Andreev.Bit
