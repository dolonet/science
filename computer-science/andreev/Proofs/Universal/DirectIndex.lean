import JointInput
import TableCost
import TruthTime
import WordArith

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {r n s : I → ℕ}

theorem left_slot_time (rs : WordTime x (fun i => marks (r i)))
    (ss : WordTime x (fun i => marks (s i))) (cut : ∀ i, r i + n i ≤ s i) :
    MapTime x (fun i => Numbering.fin (r i)) (fun i => Numbering.fin (s i))
      (fun i => leftSlot (cut i)) := by
  refine MapTime.build _ rs ss ?_
  intro J B _ y f v _ arg
  exact arg

theorem right_slot_time (rs : WordTime x (fun i => marks (r i)))
    (ns : WordTime x (fun i => marks (n i))) (ss : WordTime x (fun i => marks (s i)))
    (cut : ∀ i, r i + n i ≤ s i) :
    MapTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (s i))
      (fun i => rightSlot (cut i)) := by
  refine MapTime.build _ ns ss ?_
  intro J B _ y f v env arg
  exact (env.trans (rs.reindex f)).add arg

theorem pin_test_time (rs : WordTime x (fun i => marks (r i)))
    (ss : WordTime x (fun i => marks (s i))) :
    TestTime x (fun i => Numbering.fin (s i)) (fun i j => j.val < r i) := by
  refine TestTime.build _ ss ?_
  intro J B _ y f v env arg
  exact (arg.lt (env.trans (rs.reindex f))).ofDecide

end Andreev.Bit

#print axioms Andreev.Bit.left_slot_time
#print axioms Andreev.Bit.right_slot_time
#print axioms Andreev.Bit.pin_test_time
