import OrderedShift
import LeadingTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K R H : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (H i)] [∀ i, Fintype (R i)]
  {e : ∀ i, Numbering (R i)} {d : ∀ i, Numbering (H i)}
  {k : ∀ i, Numbering (K i)}

private theorem shiftedUnit {F C : Type} [Field F] [Fintype C]
    (S : Set C) (i : S) :
    zeroExtend S (Pi.basisFun F S i) = Pi.basisFun F C i.val := by
  classical
  ext j
  by_cases hj : j ∈ S
  · rw [show zeroExtend S (Pi.basisFun F S i) j =
          Pi.basisFun F S i ⟨j, hj⟩ from zeroExtend_on _ ⟨j, hj⟩]
    simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
  · rw [zeroExtend_off _ hj]
    have hne : (i : C) ≠ j := fun h => hj (h ▸ i.property)
    simp [Pi.basisFun_apply, Pi.single_apply, hne, Ne.symm hne]

theorem MatrixTime.shiftClock (P : ∀ i, (R i → K i) →ₗ[K i] (H i → K i))
    (hP : ∀ i, Function.Surjective (P i))
    (M : MatrixTime x d e k (fun i a r => P i (Pi.basisFun (K i) (R i) r) a))
    (hs : SizeTime x d) (rs : SizeTime x e) (field : FieldTime x k) :
    ∃ (S : ∀ i, Set (R i)) (Φ : ∀ i, (S i → K i) ≃ₗ[K i] (H i → K i)),
      TestTime x e (fun i a => a ∈ S i) ∧
      MatrixTime x d (fun i => (e i).subtype (fun a => a ∈ S i)) k
        (fun i a r => Φ i (Pi.basisFun (K i) (S i) r) a) ∧
      ∀ i, Nat.card (S i) = Fintype.card (H i) ∧ ∀ u, P i (zeroExtend (S i) u) = Φ i u := by
  let S (i : I) : Set (R i) :=
    {a | leadingCol (e i) (fun r => P i (Pi.basisFun (K i) (R i) r)) a}
  have get (i : I) : ∃ Φ : (S i → K i) ≃ₗ[K i] (H i → K i),
      Nat.card (S i) = Fintype.card (H i) ∧ ∀ u, P i (zeroExtend (S i) u) = Φ u :=
    orderedShift (e i) (P i) (hP i)
  choose Φ h using get
  have test : TestTime x e (fun i a => a ∈ S i) := M.leading hs rs field
  refine ⟨S,Φ,test,?_,h⟩
  have eq : (fun i a (r : S i) => Φ i (Pi.basisFun (K i) (S i) r) a) =
      (fun i a (r : S i) => P i (Pi.basisFun (K i) (R i) r.val) a) := by
    funext i a r
    rw [← (h i).2, shiftedUnit]
  rw [eq]
  exact M.restrictCols hs rs field.size test

#print axioms MatrixTime.shiftClock

end Andreev.Bit
