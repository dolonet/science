import ExtensionTime
import ImageNumber

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {r : I → ℕ}

/-- Number the base field by the image ranks of the Frobenius fixed points. -/
theorem number_base (h : FieldTime x k) (q : ∀ i, Extension (F i) (K i) (r i))
    (size : WordTime x (fun i => marks (Fintype.card (F i))))
    (degree : WordTime x (fun i => marks (r i))) :
    ∃ f : ∀ i, Numbering (F i), ExtensionTime x f k q := by
  have test : TestTime x k (fun i y => ∃ v, algebraMap (F i) (K i) v = y) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s v env arg
    have result := ((h.pull s env).pow arg (env.trans (size.reindex s))).eq arg
    simpa only [← Extension.fixed (q _), Extension.frob] using result
  obtain ⟨f, fs, emb⟩ :=
    test.numberImage h.size (fun i => (algebraMap (F i) (K i)).injective)
  refine ⟨f, ⟨fs, ?_, ?_⟩, h, emb, degree⟩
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

end Andreev.MatrixGate

#print axioms Andreev.MatrixGate.number_base
