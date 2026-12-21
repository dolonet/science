import CrossSystem
import SolveTrace

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {α β : ∀ i, K i} {w : ∀ i, X i → J i → F i} {b : ∀ i, J i}

theorem GeometryTime.crossMatrix (h : GeometryTime x e j f k g)
    (ha : ValueTime x k α) (hb : ValueTime x j b) :
    MatrixTime x (fun i => (e i).prod (e i)) (fun i => batchNumber (X i)) k
      (fun i => (g i).crossMatrix (α i) (b i)) := by
  refine MatrixTime.build _ (h.xs.prod h.xs) h.xs.batch h.field.ext.size ?_
  intro T B _ y s p a env hp hv
  have d := h.pull s env
  have ops := d.field.ext
  have addr := (hb.pull s env).pair hv d.xs.batch
  have t := d.t.apply ops.size addr
  have z := ((h.pairDirection ha hb).pull s env).apply ops.size hv
  have left := ops.mul (d.bent addr) (ops.div z (d.field.conj z))
  exact ops.mul left (d.frac (hp.fst d.xs) (hp.snd d.xs) t (d.field.conj t))

theorem GeometryTime.crossRhs (h : GeometryTime x e j f k g)
    (hw : MatrixTime x e j f w) (hb : ValueTime x j b) :
    MapTime x (fun i => (e i).prod (e i)) f (fun i => (g i).crossRhs (w i) (b i)) := by
  refine MapTime.build _ (h.xs.prod h.xs) h.field.base.size ?_
  intro T B _ y s p env hp
  have d := h.pull s env
  have field := d.field.base
  have a := hp.fst d.xs
  have step := hb.pull s env
  have dst := d.chart.image.apply field.size (step.pair a d.xs)
  have site := d.chart.site.apply field.size (hp.snd d.xs)
  have val := (hw.pull s env).apply d.js field.size a step
  simpa only [Geometry.crossRhs, truthBit_iff] using ValueTime.cond (dst.eq site) val field.zero

theorem GeometryTime.solveCross (h : GeometryTime x e j f k g)
    (ha : ValueTime x k α) (hm : ∀ i, (q i).σ (α i) ≠ α i)
    (ht : ∀ i, α i + (q i).σ (α i) ≠ 0) (hz : ValueTime x k β)
    (hw : MatrixTime x e j f w) (hb : ValueTime x j b) :
    ∃ v : ∀ i, Batch (X i) → F i, MapTime x (fun i => batchNumber (X i)) f v ∧
      ∀ i (p : X i × X i), (∑ a, (q i).tr (((q i).σ (β i) + algebraMap (F i) (K i) (v i a)) *
        (g i).crossMatrix (α i) (b i) p a)) = (g i).crossRhs (w i) (b i) p :=
  h.field.solveTrace (h.xs.prod h.xs) h.xs.batch (h.field.conj hz)
    (h.crossMatrix ha hb) (h.crossRhs hw hb)
    (fun i => (g i).cross_consistent (hm i) (ht i) (β i) (w i) (b i))

#print axioms GeometryTime.crossMatrix
#print axioms GeometryTime.crossRhs
#print axioms GeometryTime.solveCross

end Andreev.Bit
