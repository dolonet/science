import BackTime
import NodalTime
import TwoCoefficients
import QuadraticTraceTime

namespace Andreev.Bit

open Andreev.Two
open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

private theorem timedFront (h : GeometryTime x e j f k g) {t : ∀ i, K i}
    (ht : ValueTime x k t) : ValueTime x k (fun i => (g i).front (t i)) := by
  refine (h.field.ext.prod h.field.base.size
    (fun i a => if a ∈ (g i).A then t i - algebraMap (F i) (K i) a else 1) ?_).congr
    (fun _ => rfl) ?_
  · intro M C _ w s a env ha
    have ops := h.field.pull s env
    simpa only [truthBit_iff] using ValueTime.cond ((h.front.pull s env).apply ha)
      (ops.ext.sub (ht.pull s env) (ops.lift ha)) ops.ext.one
  · intro i
    have filter_eq : Finset.univ.filter (fun a => a ∈ (g i).A) = (g i).A := by
      ext a
      simp
    apply congrArg (fun value => marks ((k i).rank value).val)
    change (∏ a : F i, if a ∈ (g i).A then t i - algebraMap (F i) (K i) a else 1) =
      ∏ a ∈ (g i).A, (t i - algebraMap (F i) (K i) a)
    rw [← Finset.prod_filter, filter_eq]

theorem GeometryTime.plain (h : GeometryTime x e j f k g) {t : ∀ i, K i}
    (ht : ValueTime x k t) : ValueTime x k (fun i => (g i).plain (t i)) := by
  exact h.field.ext.div (h.field.ext.neg (timedFront h ht))
    (h.field.ext.nodalSlope h.backSet ht)

theorem GeometryTime.bent (h : GeometryTime x e j f k g) {p : ∀ i, J i × Batch (X i)}
    (hp : ValueTime x (fun i => pairNumber (X i) (j i)) p) :
    ValueTime x k (fun i => (g i).bent (p i)) := by
  have ht := h.t.apply h.field.ext.size hp
  exact h.field.ext.div (h.field.ext.neg (timedFront h (h.field.conj ht)))
    (h.field.ext.nodalSlope h.backSet ht)

theorem GeometryTime.scale (h : GeometryTime x e j f k g) {a : ∀ i, X i}
    (ha : ValueTime x e a) : ValueTime x f (fun i => (g i).scale (a i)) := by
  apply h.field.descend
  simp only [Geometry.scale_eq]
  exact h.field.ext.nodalValue h.backSet (h.field.lift (h.chart.site.apply h.field.base.size ha))

#print axioms Andreev.Bit.GeometryTime.plain
#print axioms Andreev.Bit.GeometryTime.bent
#print axioms Andreev.Bit.GeometryTime.scale

end Andreev.Bit
