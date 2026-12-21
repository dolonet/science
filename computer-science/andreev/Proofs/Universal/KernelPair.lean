import OrderedPairTime
import ProjectedTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V Q C R H Z : I → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (K i) (V i)] [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  [∀ i, Fintype (H i)] [∀ i, FiniteDimensional (K i) (V i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module (K i) (Q i)] [∀ i, Fintype (Z i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {d : ∀ i, Numbering (H i)} {z : ∀ i, Numbering (Z i)}

theorem MatrixTime.kernelPair (v : ∀ i, C i → V i)
    (hv : ∀ i, Submodule.span (K i) (Set.range (v i)) = ⊤)
    (a : ∀ i, V i →ₗ[K i] Q i) (b : ∀ i, Q i →ₗ[K i] (Z i → K i))
    (hb : ∀ i, Function.Injective (b i))
    (E : ∀ i, R i → V i →ₗ[K i] K i)
    (hE : ∀ i (w : ↥(LinearMap.ker (a i))), (∀ r, E i r w.val = 0) → w = 0)
    (g : ∀ i, V i →ₗ[K i] (H i → K i))
    (hg : ∀ i, Function.Surjective ((g i).comp (LinearMap.ker (a i)).subtype))
    (N : MatrixTime x z f k (fun i => generatorMatrix (v i) ((b i).comp (a i))))
    (M : MatrixTime x e f k (fun i r c => E i r (v i c)))
    (P : MatrixTime x d f k (fun i => generatorMatrix (v i) (g i)))
    (zs : SizeTime x z) (rs : SizeTime x e) (cs : SizeTime x f)
    (hs : SizeTime x d) (field : FieldTime x k) :
    ∃ (L : ∀ i, Set (R i)) (S : ∀ i, Set (L i))
      (p : ∀ i, ↥(LinearMap.ker (a i)) ≃ₗ[K i] (L i → K i))
      (Φ : ∀ i, (S i → K i) ≃ₗ[K i] (H i → K i)),
      TestTime x e (fun i r => r ∈ L i) ∧
      TestTime x (fun i => (e i).subtype (fun r => r ∈ L i)) (fun i r => r ∈ S i) ∧
      MatrixTime x d (fun i => ((e i).subtype (fun r => r ∈ L i)).subtype (fun r => r ∈ S i))
        k (fun i y r => Φ i (Pi.basisFun (K i) (S i) r) y) ∧
      ∀ i, Nat.card (L i) = finrank (K i) ↥(LinearMap.ker (a i)) ∧ Nat.card (S i) = Fintype.card (H i) ∧
        (∀ w r, p i w r = E i r.val w.val) ∧
        ∀ u, g i ((p i).symm (zeroExtend (S i) u)).val = Φ i u := by
  let proj (i : I) := clearConstraints (z i) (f i) (v i) (hv i) (a i) (b i) (hb i)
  have read := MatrixTime.projected v hv a b hb g N P zs cs hs field
  have check := MatrixTime.projected v hv a b hb (fun i => LinearMap.pi (E i))
    N M zs cs rs field
  exact MatrixTime.orderedPair (fun i => proj i ∘ v i)
    (fun i => clearConstraints_span (z i) (f i) (v i) (hv i) (a i) (b i) (hb i))
    (fun i r => (E i r).comp (LinearMap.ker (a i)).subtype) hE
    (fun i => (g i).comp (LinearMap.ker (a i)).subtype) hg check read rs cs hs field

#print axioms MatrixTime.kernelPair

end Andreev.Bit
