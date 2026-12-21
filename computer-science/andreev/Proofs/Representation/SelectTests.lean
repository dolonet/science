import ImageRows
import TestSpan
import TestColumnTime

namespace Andreev.Bit

open Polynomial Andreev.Trace FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {h p D : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Algebra (ZMod (p i)) (K i)]
  [∀ i, CharP (K i) (p i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}
  {C M : ∀ i, Polynomial (K i)}

/-- Select a basis of scalar tests and keep their underlying field points. -/
theorem FieldTime.selectTests (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (deg : WordTime x (fun i => marks (D i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i)
    (curve : MapTime x z z (fun i a => (C i).eval a))
    (prod : MapTime x z z (fun i a => (M i).eval a)) :
    ∃ U : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ U i) ∧
      (∀ i, (U i).card ≤ h i * (D i + 1)) ∧ ∀ i (P : Polynomial (K i)), P.natDegree ≤ D i →
        (Pass (p i) (h i) (C i) (M i * P) ↔ ∀ a ∈ U i, (C i).eval a ≠ 0 →
          tr (p i) (h i) ((M i).eval a * P.eval a / (C i).eval a ^ p i) = 0) := by
  have n := SizeTime.fin dim
  have m := SizeTime.fin (deg.add (WordTime.fixed x (marks 1)))
  have matrix := field.testColumns (C := C) (M := M) prime base dim deg e coord hq curve prod
  obtain ⟨len,ix,count,time,ind,span⟩ :=
    matrix.selectColumns (n.prod m) (field.size.prod n) prime
  let addr (i : I) (j : Fin (len i)) := (ix i j).1
  have points : MapTime x (fun i => Numbering.fin (len i)) z addr := by
    refine MapTime.build _ count field.size ?_
    intro J B _ w s j env hj
    have ns := n.pull s env
    exact ((time.pull s env).apply ((field.size.pull s env).prod ns) hj).fst ns
  refine ⟨fun i => Finset.univ.image (addr i),points.imageSet count field.size,?_,
    fun i => tests_of_span (e i) (C i) (M i) (D i) (ix i) (span i)⟩
  intro i
  have bound := (ind i).fintype_card_le_finrank
  simp only [finrank_pi, Fintype.card_prod, Fintype.card_fin] at bound
  exact Finset.card_image_le.trans (by simpa using bound)

#print axioms FieldTime.selectTests

end Andreev.Bit
