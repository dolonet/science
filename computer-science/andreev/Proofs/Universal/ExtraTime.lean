import GeometryTime

namespace Andreev.Bit

open Andreev.Two

section Numbering

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] [Fintype X] [Fintype J]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

noncomputable def extraNumber (f : Numbering F) (g : Geometry q x r) : Numbering g.Extra :=
  f.subtype (fun a => a ∈ g.A ∧ ∀ u, g.chart.site u ≠ a)

noncomputable def auxNumber (j : Numbering J) (f : Numbering F)
    (g : Geometry q x r) : Numbering g.Aux :=
  (extraNumber f g).sum (backNumber X j)

end Numbering

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

theorem GeometryTime.extra (h : GeometryTime x e j f k g) :
    TestTime x f (fun i a => a ∈ (g i).A ∧ ∀ u, (g i).chart.site u ≠ a) := by
  refine TestTime.build _ h.field.base.size ?_
  intro T B _ y s a env ha
  have sites := h.xs.pull s env
  have avoids : TestTime y (fun t => e (s t))
      (fun t u => (g (s t)).chart.site u ≠ a t) := by
    refine TestTime.build _ sites ?_
    intro V C _ z w v sub hv
    have old := sub.trans (env.reindex w)
    have value := (h.chart.site.pull (s ∘ w) old).apply (h.field.base.size.pull _ old) hv
    exact (value.eq (ha.pull w sub)).truthNot
  exact ((h.front.pull s env).apply ha).truthAnd (avoids.all sites)

theorem GeometryTime.auxSize (h : GeometryTime x e j f k g) :
    SizeTime x (fun i => auxNumber (j i) (f i) (g i)) :=
  (h.extra.sizeSubtype h.field.base.size).sum h.backSize

#print axioms Andreev.Bit.GeometryTime.extra
#print axioms Andreev.Bit.extraNumber
#print axioms Andreev.Bit.auxNumber
#print axioms Andreev.Bit.GeometryTime.auxSize

end Andreev.Bit
