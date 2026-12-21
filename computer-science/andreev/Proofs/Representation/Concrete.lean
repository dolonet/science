import Field27
import Switch

/-! No representation or supplied field is assumed here. -/
namespace DG285
open Andreev.Projection

/-- Literal full-length NW over our 27-element field, at the maximal
strict degree, with arbitrary coefficient and weight semirings. -/
theorem concrete27 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (coeffMap : R →+* S) (P A B : Bool → S) :
    Fintype.card K27 = 27 ∧
    (∀ d, strictCap (Fintype.card K27) d ↔ d ≤ 1) ∧
    MvPolynomial.eval₂Hom coeffMap
      (fun cell : K27 × K27 => Switch.cellWeight P A B cell.1 cell.2)
      (nisanWigderson K27 R 1) =
      P false * (A false * B false + A true * B true) +
        P true * (A false * B true + A true * B false) :=
  ⟨K27.card, strict27, Switch.nisanWigderson_switch K27.three coeffMap P A B⟩

/-- The two programs each count two lines. The arithmetic here is in ℕ. -/
theorem count27 (program : Bool) :
    MvPolynomial.eval₂Hom (RingHom.id ℕ)
      (fun cell : K27 × K27 => Switch.cellWeight
        (fun b => if b = program then 1 else 0) (fun _ => 1) (fun _ => 1)
        cell.1 cell.2) (nisanWigderson K27 ℕ 1) = 2 := by
  rw [Switch.nisanWigderson_switch K27.three]
  cases program <;> decide

/-- All 729 coefficient pairs are included before the substitution. -/
theorem sourceCard27 :
    @Fintype.card (BoundedPolynomial K27 1) (boundedPolynomialFintype 1) = 729 := by
  letI := boundedPolynomialFintype (E := K27) 1
  rw [Fintype.card_congr (Switch.affineEquiv (E := K27)), Fintype.card_prod, K27.card]

#print axioms concrete27
#print axioms count27
#print axioms sourceCard27
end DG285
