import ScaleTime
import DenominatorTime
import FixedCross
import DirectionTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

theorem GeometryTime.vK (h : GeometryTime x e j f k g) {a : ∀ i, Batch (X i)}
    (ha : ValueTime x (fun i => batchNumber (X i)) a) :
    ValueTime x k (fun i => (g i).vK (a i)) :=
  h.field.lift (h.v.apply h.field.base.size ha)

theorem GeometryTime.frac (h : GeometryTime x e j f k g)
    {a b : ∀ i, X i} {t v : ∀ i, K i}
    (ha : ValueTime x e a) (hb : ValueTime x e b) (ht : ValueTime x k t) (hv : ValueTime x k v) :
    ValueTime x k (fun i => (g i).frac (a i) (b i) (t i) (v i)) := by
  have ops := h.field.ext
  have za := h.field.lift (h.chart.site.apply h.field.base.size ha)
  have zb := h.field.lift (h.chart.site.apply h.field.base.size hb)
  exact ops.inv (ops.mul (ops.sub ht za) (ops.sub hv zb))

theorem GeometryTime.pairDirection (h : GeometryTime x e j f k g)
    {α : ∀ i, K i} {b : ∀ i, J i} (ha : ValueTime x k α) (hb : ValueTime x j b) :
    MapTime x (fun i => batchNumber (X i)) k (fun i => (g i).pairDirection (α i) (b i)) := by
  unfold Geometry.pairDirection
  refine h.field.directions (n := fun i => 2 * Fintype.card (X i)) h.xs.batch ha
    (MapTime.build _ h.xs.batch h.field.ext.size ?_)
    (MapTime.build _ h.xs.batch h.field.ext.size ?_)
    (MapTime.build _ h.xs.batch h.field.ext.size ?_)
  · intro T B _ y s a env hv
    have d := h.pull s env
    exact d.t.apply d.field.ext.size ((hb.pull s env).pair hv d.xs.batch)
  · intro T B _ y s a env hv
    have d := h.pull s env
    have test := hb.pull s env
    exact d.denominator test (d.t.apply d.field.ext.size (test.pair hv d.xs.batch))
  · intro T B _ y s a env hv
    have d := h.pull s env
    exact d.bent ((hb.pull s env).pair hv d.xs.batch)

#print axioms GeometryTime.vK
#print axioms GeometryTime.frac
#print axioms GeometryTime.pairDirection

end Andreev.Bit
