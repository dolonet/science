import Switch
import Field27

/-! The two XOR monomials in the introduction. -/

namespace Andreev.Pictures

open Andreev.Projection DG285 MvPolynomial

/-- Setting the program row to XOR gives the displayed two-term polynomial. -/
theorem threeRow_xor_weight27 (R : Type*) [CommSemiring R] :
    eval₂Hom C
      (fun cell : K27 × K27 =>
        Switch.cellWeight (fun b => if b then 1 else 0)
          (fun b => X ((0 : Fin 2), b)) (fun b => X ((1 : Fin 2), b)) cell.1 cell.2)
      (nisanWigderson K27 R 1) =
        X ((0 : Fin 2), false) * X ((1 : Fin 2), true) +
          X ((0 : Fin 2), true) * X ((1 : Fin 2), false) := by
  rw [Switch.nisanWigderson_switch K27.three]
  simp

/-- The XOR monomials are distinct over every nontrivial coefficient semiring. -/
theorem threeRow_xor_terms_ne (R : Type*) [CommSemiring R] [Nontrivial R] :
    (X ((0 : Fin 2), false) * X ((1 : Fin 2), true) : MvPolynomial (Fin 2 × Bool) R) ≠
      X ((0 : Fin 2), true) * X ((1 : Fin 2), false) := by
  intro h
  let value (i : Fin 2 × Bool) : R := if (i.1 = 0 ∧ i.2 = false) ∨
      (i.1 = 1 ∧ i.2 = true) then 1 else 0
  have he := congrArg (eval value) h
  simp [value] at he

/-- In characteristic two the count vanishes after setting the four variables to one. -/
theorem threeRow_xor_weight27_ones (R : Type*) [CommSemiring R] (h2 : (2 : R) = 0) :
    eval (fun _ => 1)
      (eval₂Hom C
        (fun cell : K27 × K27 =>
          Switch.cellWeight (fun b => if b then 1 else 0)
            (fun b => X ((0 : Fin 2), b)) (fun b => X ((1 : Fin 2), b)) cell.1 cell.2)
        (nisanWigderson K27 R 1)) = 0 := by
  rw [threeRow_xor_weight27]
  simpa [one_add_one_eq_two] using h2

#print axioms Andreev.Pictures.threeRow_xor_weight27
#print axioms Andreev.Pictures.threeRow_xor_terms_ne
#print axioms Andreev.Pictures.threeRow_xor_weight27_ones

end Andreev.Pictures
