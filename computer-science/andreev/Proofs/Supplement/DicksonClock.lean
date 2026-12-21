import DicksonFiber
import FieldInverse
import SearchNumber
import TableCost
import TruthTime

namespace Andreev.Bit

open Andreev.Dickson

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {k : ∀ i, Numbering (K i)}

private theorem FieldTime.dicksonRoots (h : FieldTime x k) {z : ∀ i, K i}
    (hz : ValueTime x k z) : TestTime x k (fun i t => D t = z i) := by
  refine TestTime.build _ h.size ?_
  intro J B _ y s t env ht
  have g := h.pull s env
  have one := g.one
  have three := g.add (g.add one one) one
  have cube := g.mul (g.mul ht ht) ht
  have value : ValueTime y (fun j => k (s j)) (fun j => D (t j)) := by
    simpa only [D, pow_succ, pow_zero, one_mul, one_add_one_eq_two, two_add_one_eq_three] using
      g.sub cube (g.mul three ht)
  exact value.eq (hz.pull s env)

theorem FieldTime.dickson [∀ i, Fintype (K i)] (h : FieldTime x k) :
    TestTime x k (fun _ z => 2 ≤ (fiber z).card) ∧
      TestTime x k (fun _ z => (fiber z).card = 0) := by
  constructor
  · refine TestTime.build _ h.size ?_
    intro J B _ y s z env hz
    have g := h.pull s env
    change WordTime y (fun j => [truthBit (1 < (fiber (z j)).card)])
    simp only [Finset.one_lt_card, mem_fiber]
    refine TestTime.any ?_ g.size
    refine TestTime.build _ g.size ?_
    intro L C _ w t a env' ha
    have g' := g.pull t env'
    have roots := g'.dicksonRoots (hz.pull t env')
    apply (roots.apply ha).truthAnd
    refine TestTime.any ?_ g'.size
    refine TestTime.build _ g'.size ?_
    intro M E _ v u b env'' hb
    exact ((roots.pull u env'').apply hb).truthAnd
      (((ha.pull u env'').eq hb).truthNot)
  · refine TestTime.build _ h.size ?_
    intro J B _ y s z env hz
    have g := h.pull s env
    simpa only [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty,
      Finset.Nonempty, mem_fiber] using ((g.dicksonRoots hz).any g.size).truthNot

#print axioms Andreev.Bit.FieldTime.dickson

end Andreev.Bit
