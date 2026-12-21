import ExtensionTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} {k : ∀ i, Numbering (K i)}

theorem TestTime.restrictPair {p : ∀ i, K i → Prop} {P : ∀ i, K i × K i → Prop}
    (h : TestTime x (fun i => (k i).prod (k i)) P) (sz : SizeTime x k)
    (test : TestTime x k p) :
    TestTime x (fun i => ((k i).subtype (p i)).prod ((k i).subtype (p i)))
      (fun i z => P i (z.1.val, z.2.val)) := by
  have sub := test.sizeSubtype sz
  refine TestTime.build _ (sub.prod sub) ?_
  intro J B _ y s z env hz
  have width := sz.pull s env
  have subWidth := sub.pull s env
  have test' := test.pull s env
  have left := test'.subtypeVal width (hz.fst subWidth)
  have right := test'.subtypeVal width (hz.snd subWidth)
  exact (h.pull s env).apply (left.pair right width)

variable {F V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, Fintype (V i)] {f : ∀ i, Numbering (F i)} {v : ∀ i, Numbering (V i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)} {a : ∀ i, Sites (q i) (V i)}

theorem ExtensionTime.columns (h : ExtensionTime x f k q)
    (sz : SizeTime x v) (site : MapTime x v k (fun i => (a i).x)) :
    MatrixTime x (fun i => (v i).prod (v i)) k k
      (fun i => Matrix.of fun c w => direction (a i).x w ((q i).σ w) c) := by
  refine MatrixTime.build _ (sz.prod sz) h.ext.size h.ext.size ?_
  intro J B _ y s c w env hc hw
  have g := h.pull s env
  have width := sz.pull s env
  have site' := site.pull s env
  have left := site'.apply g.ext.size (hc.fst width)
  have right := site'.apply g.ext.size (hc.snd width)
  exact g.ext.div g.ext.one (g.ext.mul (g.ext.sub left hw) (g.ext.sub (g.conj hw) right))

#print axioms Andreev.Bit.TestTime.restrictPair
#print axioms Andreev.Bit.ExtensionTime.columns

end Andreev.Bit
