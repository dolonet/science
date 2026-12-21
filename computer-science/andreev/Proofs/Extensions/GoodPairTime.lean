import PairSymbol
import FieldArithmetic
import PacketSetup

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll Andreev.MatrixGate

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)} {u : ∀ i, F i}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)}

theorem FieldTime.goodPair [∀ i, Fintype (F i)] (ops : FieldTime x f)
    (size : ∀ i, 4 ≤ Fintype.card (F i)) :
    ∃ u : ∀ i, F i, ValueTime x f u ∧ ∀ i, Good (u i) := by
  have check : TestTime x f (fun _ z => Good z) := by
    refine TestTime.build _ ops.size ?_
    intro J B _ y r z env hz
    have H := ops.pull r env
    have neg : ValueTime y (fun j => f (r j)) (fun _ => -1) := by
      simpa only [zero_sub] using H.sub H.zero H.one
    exact (hz.eq H.zero).truthNot.truthAnd
      ((hz.eq H.one).truthNot.truthAnd (hz.eq neg).truthNot)
  have ex (i : I) := good_exists (F i) (size i)
  exact ⟨_,check.first ops.size ex,fun i => (f i).first_spec _ (ex i)⟩

#print axioms FieldTime.goodPair

end Andreev.Bit
