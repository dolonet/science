import QuadraticTime

namespace Andreev.Bit

open Andreev.Two

/-- A timed embedding into a timed extension transports base-field arithmetic. -/
theorem FieldTime.quadratic {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
    [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] {f : ∀ i, Numbering (F i)}
    {k : ∀ i, Numbering (K i)} (h : FieldTime x k) (fs : SizeTime x f)
    (emb : MapTime x f k (fun i => algebraMap (F i) (K i))) (q : ∀ i, SquareField (F i) (K i)) :
    QuadraticTime x f k q := by
  refine ⟨⟨fs, ?_, ?_⟩, h, emb⟩
  · refine MapTime.build _ (fs.prod fs) fs ?_
    intro J B _ y s z env hz
    have base := fs.pull s env
    have ext := h.pull s env
    have lift := emb.pull s env
    refine lift.preimage base ext.size (fun j => (algebraMap (F (s j)) (K (s j))).injective) ?_
    simpa only [map_add] using
      ext.add (lift.apply ext.size (hz.fst base)) (lift.apply ext.size (hz.snd base))
  · refine MapTime.build _ (fs.prod fs) fs ?_
    intro J B _ y s z env hz
    have base := fs.pull s env
    have ext := h.pull s env
    have lift := emb.pull s env
    refine lift.preimage base ext.size (fun j => (algebraMap (F (s j)) (K (s j))).injective) ?_
    simpa only [map_mul] using
      ext.mul (lift.apply ext.size (hz.fst base)) (lift.apply ext.size (hz.snd base))

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.quadratic
