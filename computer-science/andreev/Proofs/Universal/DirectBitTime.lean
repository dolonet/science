import PrivatePanel
import PrivateTest
import FrameTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)] {f : ∀ i, Numbering (F i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  {v w : ∀ i, F i} {a : ∀ i, PackSite (d i)} {j : ∀ i, PackPoint (s i) (d i)}

theorem FrameTime.lowBit (t : FrameTime x f num e) (hm : ∀ i, 0 < m i)
    (hv : ValueTime x f v) :
    ValueTime x (fun _ => num) (fun i => (e i).lowBit (hm i) (v i)) := by
  have column : ValueTime x (fun i => Numbering.fin (m i)) (fun i => ⟨0, hm i⟩) :=
    WordTime.fixed x (marks 0)
  exact t.bits.apply t.width (WordTime.fixed x (marks num.size)) hv column

theorem FrameTime.privateRule (t : FrameTime x f num e) (hm : ∀ i, 0 < m i)
    {pin : I → Prop} (hp : WordTime x (fun i => [truthBit (pin i)]))
    (hv : ValueTime x f v) (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit ((e i).PrivateRule (hm i) (pin i) 0 (v i) (w i))]) := by
  have zero : ValueTime x (fun _ => num) (fun _ => (0 : Bit)) :=
    WordTime.fixed x (marks (num.rank 0).val)
  have low := (t.lowBit hm hv).eq zero
  have dataOK := ((hv.eq t.ops.zero).truthOr (hv.eq t.ops.one)).truthAnd (hw.eq t.ops.zero)
  refine ((hp.truthAnd low).truthOr (hp.truthNot.truthAnd dataOK)).congr (fun _ => rfl) ?_
  intro i
  by_cases h : pin i
  · rw [(e i).private_pin (hm i) _ _ _ _ h]
    simp [h]
  · simp [BitFrame.PrivateRule, h]

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.lowBit
#print axioms Andreev.Bit.FrameTime.privateRule
