import WideLarge
import WideLinear
import WideRoom
import WideSmall

namespace Andreev.Bit.WideInput

open Andreev.Network DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem small_built {I : Type*} (s : I → WideInput)
    (small : ∀ i, (s i).a.p ≤ 3) (gap : ∀ i, (s i).Gap) : Built s := by
  apply linear_built
  intro i m pos size root cut
  have hc := card_residue (s i).a.f (s i).a.monic
  have large := (gap i).room size
  rw [hc] at root large
  exact wide_small (Fact.out : (s i).a.p.Prime).two_le (small i) pos root cut
    (s i).a.upper (s i).inc large

/-- A single timed construction given a mask of retained rows. For
characteristics two and three the mask may always be empty. -/
theorem point_graph {I : Type*} (s : I → WideInput) (point : ∀ i, (s i).Point) :
    Advised s := by
  let x (i : I) := (s i).word
  have input : WordTime x (fun i => (s i).a.word) := (WordTime.self x).left
  have prime := BuildInput.prime_time.pull (fun i => (s i).a) input
  have test : WordTime x (fun i => [truthBit (5 ≤ (s i).a.p)]) :=
    WordTime.ofDecide ((WordTime.fixed x (marks 5)).le
      (show WordTime x (fun i => marks (s i).a.p) from prime.size))
  unfold Advised
  refine AdvisedTable.cases test ?_ ?_
  · exact large_advised (fun i : {i // 5 ≤ (s i).a.p} => s i.val)
      (fun i => i.property) (fun i => (point i.val).gap)
  · let r := fun i : {i // ¬5 ≤ (s i).a.p} => s i.val
    have low (i : {i // ¬5 ≤ (s i).a.p}) : (r i).a.p ≤ 3 := by
      have ne : (r i).a.p ≠ 4 := by
        intro h
        have hp := (r i).a.hp.out
        rw [h] at hp
        exact (by decide : ¬Nat.Prime 4) hp
      have := i.property
      dsimp only [r] at *
      omega
    obtain ⟨t, time⟩ := small_built r low (fun i => (point i.val).gap)
    exact AdvisedTable.ofTimed time

#print axioms small_built
#print axioms point_graph

end Andreev.Bit.WideInput
