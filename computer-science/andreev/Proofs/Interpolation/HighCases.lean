import HighMargin
import WidePoint

namespace Andreev.Bit.WideInput

open Andreev.Network DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem high_cases {I : Type*} (s : I → WideInput)
    (bound : ∀ i, (194016000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      highMargin (Q (s i).a.f) (s i).cap)
    (large : Built (fun i : {j // 5 ≤ (s j).a.p} => s i.val)) : Built s := by
  let x (i : I) := (s i).word
  have input : WordTime x (fun i => (s i).a.word) := (WordTime.self x).left
  have prime := BuildInput.prime_time.pull (fun i => (s i).a) input
  have test : WordTime x (fun i => [truthBit (5 ≤ (s i).a.p)]) :=
    WordTime.ofDecide ((WordTime.fixed x (marks 5)).le
      (show WordTime x (fun i => marks (s i).a.p) from prime.size))
  unfold Built
  refine GraphTableTime.cases test large ?_
  apply small_built
  · intro i
    have ne : (s i.val).a.p ≠ 4 := by
      intro hp
      have prime := (s i.val).a.hp.out
      rw [hp] at prime
      exact (by decide : ¬Nat.Prime 4) prime
    omega
  · intro i
    apply Point.gap
    have hc : Fintype.card (AdjoinRoot (s i.val).a.f) = Q (s i.val).a.f :=
      card_residue _ _
    have hq : 2 ≤ Q (s i.val).a.f := hc ▸ Fintype.one_lt_card
    exact (high_budget hq (bound i.val)).2.1

end Andreev.Bit.WideInput

#print axioms Andreev.Bit.WideInput.high_cases
