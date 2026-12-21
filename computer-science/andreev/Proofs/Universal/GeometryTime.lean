import ChartChoice
import RowAddresses
import QuadraticTime
import FilterTime
import ArmSets

namespace Andreev.Bit

open Andreev.Two

abbrev batchNumber (X : Type) [Fintype X] : Numbering (Batch X) :=
  Numbering.fin (2 * Fintype.card X)

abbrev pairNumber (X : Type) [Fintype X] {J : Type} (j : Numbering J) :
    Numbering (J × Batch X) := j.prod (batchNumber X)

abbrev backNumber (X : Type) [Fintype X] {J : Type} (j : Numbering J) :
    Numbering (Back X J) :=
  (batchNumber X).sum ((pairNumber X j).prod Numbering.bool)

variable {I U : Type*} {A B : Type} {x : I → List A} {y : U → List B}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}

structure GeometryTime (x : I → List A) (e : ∀ i, Numbering (X i))
    (j : ∀ i, Numbering (J i)) (f : ∀ i, Numbering (F i)) (k : ∀ i, Numbering (K i))
    (g : ∀ i, Geometry (q i) (u i) (r i)) : Prop where
  field : QuadraticTime x f k q
  xs : SizeTime x e
  js : SizeTime x j
  chart : ChartTime x e j f (fun i => (g i).chart)
  front : TestTime x f (fun i a => a ∈ (g i).A)
  v : MapTime x (fun i => batchNumber (X i)) f (fun i a => (g i).v a)
  t : MapTime x (fun i => pairNumber (X i) (j i)) k (fun i => (g i).t)

variable [Fintype A]

theorem GeometryTime.pull (h : GeometryTime x e j f k g) (s : U → I)
    (env : WordTime y (fun a => x (s a))) :
    GeometryTime y (fun a => e (s a)) (fun a => j (s a)) (fun a => f (s a))
      (fun a => k (s a)) (fun a => g (s a)) :=
  ⟨h.field.pull s env, h.xs.pull s env, h.js.pull s env,
    ⟨h.chart.pole.pull s env,h.chart.site.pull s env,h.chart.image.pull s env,h.chart.flip.pull s env⟩,
    h.front.pull s env, h.v.pull s env, h.t.pull s env⟩

theorem SizeTime.batch (xs : SizeTime x e) : SizeTime x (fun i => batchNumber (X i)) := by
  have n : WordTime x (fun i => marks (Fintype.card (X i))) := by
    simpa only [SizeTime, Numbering.size_card] using xs
  exact WordTime.mul (WordTime.fixed x (marks 2)) n

theorem GeometryTime.backSize (h : GeometryTime x e j f k g) :
    SizeTime x (fun i => backNumber (X i) (j i)) :=
  h.xs.batch.sum ((h.js.prod h.xs.batch).prod
    (show SizeTime x (fun _ => Numbering.bool) from WordTime.fixed x (marks 2)))

#print axioms GeometryTime
#print axioms GeometryTime.pull
#print axioms SizeTime.batch
#print axioms GeometryTime.backSize

end Andreev.Bit
