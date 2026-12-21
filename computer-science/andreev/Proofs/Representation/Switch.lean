import Andreev.Projection
import Mathlib.Tactic.Ring

/-! The three-row switch between equality and XOR. -/

open scoped BigOperators Classical
open Andreev.Projection

namespace DG285.Switch

variable {E S : Type*} [Field E] [CommSemiring S]

abbrev Affine (E : Type*) [Field E] := BoundedPolynomial E 1

private noncomputable def interpolate (u v : E) : Affine E :=
  ⟨Polynomial.C u + Polynomial.monomial 1 (v - u), by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [Polynomial.coeff_C, Polynomial.coeff_monomial,
      Nat.ne_of_gt (Nat.zero_lt_of_lt hn), Nat.ne_of_lt hn]⟩

private theorem interpolate_eval (u v row : E) :
    (interpolate u v).val.eval row = u + (v - u) * row := by
  simp [interpolate, sub_mul]

/-- Every pair of values on the data rows specifies exactly one affine polynomial. -/
noncomputable def affineEquiv : Affine E ≃ E × E where
  toFun p := (p.val.eval 0, p.val.eval 1)
  invFun uv := interpolate uv.1 uv.2
  left_inv p := by
    apply Subtype.ext
    have hform : p.val =
        Polynomial.C (p.val.coeff 0) + Polynomial.monomial 1 (p.val.coeff 1) := by
      calc
        p.val = ∑ n ∈ Finset.range 2, Polynomial.monomial n (p.val.coeff n) :=
          p.val.as_sum_range' 2 (Nat.lt_succ_of_le p.property)
        _ = _ := by simp [Finset.sum_range_succ, Polynomial.monomial_zero_left]
    have h0 : p.val.eval 0 = p.val.coeff 0 := by
      conv_lhs => rw [hform]
      simp
    have h1 : p.val.eval 1 = p.val.coeff 0 + p.val.coeff 1 := by
      conv_lhs => rw [hform]
      simp
    change Polynomial.C (p.val.eval 0) + Polynomial.monomial 1
      (p.val.eval 1 - p.val.eval 0) = p.val
    rw [h0, h1, add_sub_cancel_left]
    exact hform.symm
  right_inv uv := by
    apply Prod.ext
    · change (interpolate uv.1 uv.2).val.eval 0 = uv.1
      simp [interpolate_eval]
    · change (interpolate uv.1 uv.2).val.eval 1 = uv.2
      simp [interpolate_eval]

/-- Data rows have two allowed columns, one for each bit. -/
noncomputable def dataWeight (w : Bool → S) (col : E) : S :=
  if col = 0 then w false else if col = 1 then w true else 0

/-- The equality menu is {0,1} and the XOR menu is {2}. -/
noncomputable def menuWeight (P : Bool → S) (col : E) : S :=
  if col = 0 ∨ col = 1 then P false else if col = 2 then P true else 0

/-- Mark exactly the indicated columns on rows 0, 1, and 2, and give
every cell in the other rows weight one. -/
noncomputable def cellWeight (P A B : Bool → S) (row col : E) : S :=
  if row = 0 then dataWeight A col
  else if row = 1 then dataWeight B col
  else if row = 2 then menuWeight P col
  else 1

private theorem graph_product [Fintype E] {p : Polynomial E}
    (h20 : (2 : E) ≠ 0) (h21 : (2 : E) ≠ 1) (P A B : Bool → S) :
    (∏ row : E, cellWeight P A B row (p.eval row)) =
      dataWeight A (p.eval 0) * dataWeight B (p.eval 1) * menuWeight P (p.eval 2) := by
  let rows : Finset E := {0, 1, 2}
  let weight := fun row : E => cellWeight P A B row (p.eval row)
  calc
    ∏ row : E, weight row = ∏ row ∈ rows, weight row := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro row _ hr
      have h := not_or.mp (show ¬ (row = 0 ∨ row = 1 ∨ row = 2) by
        simpa [rows] using hr)
      simp [weight, cellWeight, h.1, (not_or.mp h.2).1, (not_or.mp h.2).2]
    _ = _ := by
      simp [rows, weight, cellWeight, h20, h21, Finset.prod_insert,
        show (0 : E) ≠ 2 from Ne.symm h20, show (1 : E) ≠ 2 from Ne.symm h21, mul_assoc]

private theorem sum_bits [Fintype E] (w : Bool → S) (g : E → S) :
    (∑ a : E, dataWeight w a * g a) = w false * g 0 + w true * g 1 := by
  calc
    _ = ∑ a ∈ ({0, 1} : Finset E), dataWeight w a * g a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have h := not_or.mp (show ¬ (a = 0 ∨ a = 1) by simpa using ha)
      simp [dataWeight, h.1, h.2]
    _ = _ := by simp [Finset.sum_insert, dataWeight]

/-- The full degree-one NW polynomial simultaneously weights the equality
and XOR programs over every finite field of characteristic three. -/
theorem nisanWigderson_switch {R : Type*} [CommSemiring R] [Fintype E]
    (h3 : (3 : E) = 0) (coeffMap : R →+* S) (P A B : Bool → S) :
    MvPolynomial.eval₂Hom coeffMap
      (fun cell : E × E => cellWeight P A B cell.1 cell.2) (nisanWigderson E R 1) =
      P false * (A false * B false + A true * B true) +
        P true * (A false * B true + A true * B false) := by
  have h20 : (2 : E) ≠ 0 := by
    intro h
    have hc : (3 : E) = 2 + 1 := by ring
    rw [h, zero_add, h3] at hc
    exact one_ne_zero hc.symm
  have h21 : (2 : E) ≠ 1 := fun h => one_ne_zero (add_left_cancel (show
    (1 : E) + 1 = 1 + 0 by simpa only [one_add_one_eq_two, add_zero] using h))
  have h11 : -(1 : E) - 1 = 1 := by
    calc
      -(1 : E) - 1 = 1 - 3 := by ring
      _ = 1 := by rw [h3, sub_zero]
  have h10 : -(1 : E) = 2 := by
    calc
      -(1 : E) = 2 - 3 := by ring
      _ = 2 := by rw [h3, sub_zero]
  have hsub : (2 : E) - 1 = 1 := by ring
  letI := boundedPolynomialFintype (E := E) 1
  simp only [nisanWigderson, map_sum, map_prod, MvPolynomial.eval₂Hom_X']
  calc
    _ = ∑ uv : E × E, dataWeight A uv.1 * (dataWeight B uv.2 *
          menuWeight P (-uv.1 - uv.2)) := by
      apply Fintype.sum_equiv affineEquiv
      intro p
      let uv : E × E := affineEquiv p
      have hp : interpolate uv.1 uv.2 = p := affineEquiv.symm_apply_apply p
      have hthird : uv.1 + (uv.2 - uv.1) * 2 = -uv.1 - uv.2 := by
        calc
          _ = -uv.1 - uv.2 + 3 * uv.2 := by ring
          _ = _ := by simp [h3]
      change (∏ row : E, cellWeight P A B row (p.val.eval row)) =
        dataWeight A uv.1 * (dataWeight B uv.2 * menuWeight P (-uv.1 - uv.2))
      conv_lhs => rw [← hp, graph_product h20 h21, interpolate_eval, interpolate_eval,
        interpolate_eval]
      simp [hthird, mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_bits]
      simp [menuWeight, h10, h11, hsub, h20, h21, mul_add]
      ac_rfl

#print axioms affineEquiv
#print axioms nisanWigderson_switch

end DG285.Switch
