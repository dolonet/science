import GeometryTime
import PolePair

namespace Andreev.Bit

open Andreev.Two Polynomial
open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

theorem GeometryTime.denominator (h : GeometryTime x e j f k g)
    {a : ∀ i, J i} {t : ∀ i, K i} (ha : ValueTime x j a) (ht : ValueTime x k t) :
    ValueTime x k (fun i => (((g i).chart.denominator (a i)).map
      (algebraMap (F i) (K i))).eval (t i)) := by
  have sites := h.field.ext.prod h.xs
    (fun i b => t i - algebraMap (F i) (K i) ((g i).chart.site b)) (by
      intro U B _ y s b env hb
      have field := h.field.pull s env
      exact field.ext.sub (ht.pull s env)
        (field.lift ((h.chart.site.pull s env).apply field.base.size hb)))
  have images := h.field.ext.prod h.xs
    (fun i b => t i - algebraMap (F i) (K i) ((g i).chart.image (a i) b)) (by
      intro U B _ y s b env hb
      have field := h.field.pull s env
      exact field.ext.sub (ht.pull s env)
        (field.lift ((h.chart.image.pull s env).apply field.base.size
          ((ha.pull s env).pair hb (h.xs.pull s env)))))
  simpa only [Andreev.Two.SiteChart.denominator, eval_map, eval₂_mul, Lagrange.nodal,
    eval₂_finset_prod, eval₂_sub, eval₂_X, eval₂_C] using h.field.ext.mul sites images

#print axioms Andreev.Bit.GeometryTime.denominator

end Andreev.Bit
