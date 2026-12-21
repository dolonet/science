import CoordinateColumns
import DualClock
import ShiftClock

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V C R H : I → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (K i) (V i)] [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  [∀ i, Fintype (H i)] [∀ i, FiniteDimensional (K i) (V i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {d : ∀ i, Numbering (H i)}

/-- Both basis selections use only the tables of checks and readout on
a spanning family. No coordinates of the spanning vectors are required. -/
theorem MatrixTime.orderedPair (v : ∀ i, C i → V i)
    (hv : ∀ i, Submodule.span (K i) (Set.range (v i)) = ⊤)
    (E : ∀ i, R i → V i →ₗ[K i] K i)
    (hE : ∀ i w, (∀ a, E i a w = 0) → w = 0)
    (g : ∀ i, V i →ₗ[K i] (H i → K i)) (hg : ∀ i, Function.Surjective (g i))
    (M : MatrixTime x e f k (fun i a c => E i a (v i c)))
    (P : MatrixTime x d f k (fun i => generatorMatrix (v i) (g i)))
    (rs : SizeTime x e) (cs : SizeTime x f) (hs : SizeTime x d) (field : FieldTime x k) :
    ∃ (L : ∀ i, Set (R i)) (S : ∀ i, Set (L i))
      (p : ∀ i, V i ≃ₗ[K i] (L i → K i)) (Φ : ∀ i, (S i → K i) ≃ₗ[K i] (H i → K i)),
      TestTime x e (fun i a => a ∈ L i) ∧
      TestTime x (fun i => (e i).subtype (fun a => a ∈ L i)) (fun i a => a ∈ S i) ∧
      MatrixTime x d (fun i => ((e i).subtype (fun a => a ∈ L i)).subtype (fun a => a ∈ S i))
        k (fun i a r => Φ i (Pi.basisFun (K i) (S i) r) a) ∧
      ∀ i, Nat.card (L i) = finrank (K i) (V i) ∧ Nat.card (S i) = Fintype.card (H i) ∧
        (∀ w a, p i w a = E i a.val w) ∧ ∀ u, g i ((p i).symm (zeroExtend (S i) u)) = Φ i u := by
  obtain ⟨L,p,tL,table,spec⟩ := M.dualClock v hv E hE rs cs field
  letI : ∀ i, Fintype (L i) := fun i =>
    Fintype.ofEquiv _ ((e i).subtype (fun a => a ∈ L i)).elem
  have ls := tL.sizeSubtype rs
  have images := table.coordinateColumns v hv p g P ls cs hs field
  let G (i : I) := (g i).comp (p i).symm.toLinearMap
  have surj (i : I) : Function.Surjective (G i) := (hg i).comp (p i).symm.surjective
  obtain ⟨S,Φ,tS,cols,shift⟩ := MatrixTime.shiftClock G surj images hs ls field
  exact ⟨L,S,p,Φ,tL,tS,cols,fun i =>
    ⟨(spec i).1,(shift i).1,(spec i).2,(shift i).2⟩⟩

#print axioms MatrixTime.orderedPair

end Andreev.Bit
