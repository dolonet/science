import QuadraticTime
import LineReadout

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)} {b d z : ∀ i, K i}

theorem QuadraticTime.coords (h : QuadraticTime x f k q) (hb : ValueTime x k b)
    (moved : ∀ i, (q i).σ (b i) ≠ b i) (hz : ValueTime x k z) :
    ValueTime x (fun i => (f i).prod (f i)) (fun i => (q i).coords (moved i) (z i)) := by
  let src := h.base.size.prod h.base.size
  let g (i : I) := ((q i).coords (moved i)).symm
  have time : MapTime x (fun i => (f i).prod (f i)) k (fun i => g i) := by
    refine MapTime.build _ src h.ext.size ?_
    intro J B _ y s p env hp
    have hJ := h.pull s env
    have hfirst := hJ.lift (hp.fst hJ.base.size)
    have hsecond := hJ.lift (hp.snd hJ.base.size)
    simpa only [g, SquareField.coords_symm] using
      hJ.ext.add hsecond (hJ.ext.mul (hb.pull s env) hfirst)
  refine time.preimage src h.ext.size (fun i => (g i).injective) ?_
  simpa only [g, LinearEquiv.symm_apply_apply] using hz

theorem QuadraticTime.lineTest (h : QuadraticTime x f k q) (hb : ValueTime x k b)
    (moved : ∀ i, (q i).σ (b i) ≠ b i) (hd : ValueTime x k d) (hz : ValueTime x k z) :
    ValueTime x f (fun i => (q i).lineTest (moved i) (d i) (z i)) :=
  (h.coords hb moved (h.ext.mul (h.ext.inv hd) hz)).fst h.base.size

#print axioms Andreev.Bit.QuadraticTime.coords
#print axioms Andreev.Bit.QuadraticTime.lineTest

end Andreev.Bit
