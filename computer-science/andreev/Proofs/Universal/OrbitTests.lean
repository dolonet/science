import ExtensionTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}

theorem ExtensionTime.full (h : ExtensionTime x f k q) :
    TestTime x k (fun i => (q i).Full) := by
  refine TestTime.build _ h.ext.size ?_
  intro J B _ y s z env hz
  have g := h.pull s env
  change WordTime y (fun j => [truthBit (Function.Injective
    (fun a : Fin (r (s j)) => (q (s j)).σ^[a.val] (z j)))])
  have count : SizeTime y (fun j => Numbering.fin (r (s j))) := g.length
  refine TestTime.all ?_ count
  refine TestTime.build _ count ?_
  intro L C _ w t a env' ha
  have count' := count.pull t env'
  refine TestTime.all ?_ count'
  refine TestTime.build _ count' ?_
  intro M D _ v u b env'' hb
  have g'' := (g.pull t env').pull u env''
  have center := (hz.pull t env').pull u env''
  have left := ha.pull u env''
  have orbitEq := (g''.iter center left).eq (g''.iter center hb)
  simpa only [not_and_not_right] using (orbitEq.truthAnd (left.eq hb).truthNot).truthNot

theorem ExtensionTime.same (h : ExtensionTime x f k q) :
    TestTime x (fun i => (k i).prod (k i)) (fun i z => (q i).key z.1 = (q i).key z.2) := by
  refine TestTime.build _ (h.ext.size.prod h.ext.size) ?_
  intro J B _ y s z env hz
  have g := h.pull s env
  simp only [Extension.key_eq]
  have count : SizeTime y (fun j => Numbering.fin (r (s j))) := g.length
  refine TestTime.any ?_ count
  refine TestTime.build _ count ?_
  intro L C _ w t a env' ha
  have g' := g.pull t env'
  have pair := hz.pull t env'
  exact (pair.fst g'.ext.size).eq (g'.iter (pair.snd g'.ext.size) ha)

#print axioms Andreev.Bit.ExtensionTime.full
#print axioms Andreev.Bit.ExtensionTime.same

end Andreev.Bit
