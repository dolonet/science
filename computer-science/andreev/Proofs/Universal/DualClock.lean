import OrderedDual
import GeneratorImages
import LeadingTime

namespace Andreev.Bit

open Andreev.Two FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V C R : I → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (K i) (V i)] [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  [∀ i, FiniteDimensional (K i) (V i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)}

theorem MatrixTime.dualClock (v : ∀ i, C i → V i)
    (hv : ∀ i, Submodule.span (K i) (Set.range (v i)) = ⊤)
    (E : ∀ i, R i → V i →ₗ[K i] K i)
    (hE : ∀ i w, (∀ a, E i a w = 0) → w = 0)
    (M : MatrixTime x e f k (fun i a c => E i a (v i c)))
    (rs : SizeTime x e) (cs : SizeTime x f) (field : FieldTime x k) :
    ∃ (L : ∀ i, Set (R i)) (p : ∀ i, V i ≃ₗ[K i] (L i → K i)),
      TestTime x e (fun i a => a ∈ L i) ∧
      MatrixTime x (fun i => (e i).subtype (fun a => a ∈ L i)) f k
        (fun i => generatorMatrix (v i) (p i).toLinearMap) ∧
      ∀ i, Nat.card (L i) = finrank (K i) (V i) ∧
        ∀ w a, p i w a = E i a.val w := by
  let L (i : I) : Set (R i) := {a | leadingCol (e i) (fun r c => E i r (v i c)) a}
  have get (i : I) : ∃ p : V i ≃ₗ[K i] (L i → K i),
      Nat.card (L i) = finrank (K i) (V i) ∧ ∀ w a, p w a = E i a.val w :=
    orderedDual (e i) (E i) (hE i) (v i) (hv i)
  choose p hp using get
  have tr := M.transpose rs cs field.size
  have test : TestTime x e (fun i a => a ∈ L i) := tr.leading cs rs field
  refine ⟨L,p,test,?_,hp⟩
  have sub := tr.restrictCols cs rs field.size test
  have eq : (fun i => generatorMatrix (v i) (p i).toLinearMap) =
      (fun i (a : L i) c => E i a.val (v i c)) := by
    funext i a c
    exact (hp i).2 _ _
  rw [eq]
  exact sub.transpose cs (test.sizeSubtype rs) field.size

#print axioms MatrixTime.dualClock

end Andreev.Bit
