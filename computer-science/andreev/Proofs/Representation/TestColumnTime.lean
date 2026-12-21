import UnitVector
import TraceSum

namespace Andreev.Bit

open Polynomial Andreev.Trace

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {h p D : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}
  {C M : ∀ i, Polynomial (K i)}

/-- Evaluate one scalar component of each trace condition on each monomial
with a coordinate unit as coefficient. -/
theorem FieldTime.testColumns (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (deg : WordTime x (fun i => marks (D i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i)
    (curve : MapTime x z z (fun i a => (C i).eval a))
    (prod : MapTime x z z (fun i a => (M i).eval a)) :
    MatrixTime x (fun i => (Numbering.fin (h i)).prod (Numbering.fin (D i + 1)))
      (fun i => (z i).prod (Numbering.fin (h i))) f
      (fun i => Andreev.Bit.testColumns (e i) (C i) (M i) (D i)) := by
  have n := SizeTime.fin dim
  have m := SizeTime.fin (deg.add (WordTime.fixed x (marks 1)))
  have vectors := MatrixTime.unitVector (e := e) coord prime field.size dim
  refine MatrixTime.build _ (n.prod m) (field.size.prod n) prime.size ?_
  intro J B _ w s r j env hr hj
  have ops := field.pull s env
  have ns := n.pull s env
  have ms := m.pull s env
  have hp := env.trans (base.reindex s)
  have size (i : J) : (z (s i)).size = p (s i) ^ h (s i) :=
    (Numbering.size_card _).trans (hq _)
  have a := hj.fst ns
  have vector := (vectors.pull s env).apply ops.size (hr.fst ms)
  have point := ops.mul vector (ops.pow a (n := fun i => (r i).2.val) (hr.snd ms))
  have lhs := ops.mul ((prod.pull s env).apply ops.size a) point
  have rhs := ops.pow ((curve.pull s env).apply ops.size a) hp
  have tr := ops.traceSum hp (env.trans (dim.reindex s)) size
    (fun i => (Fact.out : (p (s i)).Prime).pos) (ops.div lhs rhs)
  exact (coord.pull s env).apply ns (prime.size.pull s env) tr (hj.snd ns)

#print axioms FieldTime.testColumns

end Andreev.Bit
