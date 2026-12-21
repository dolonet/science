import Andreev.Projection
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.FullRows

open Polynomial Andreev.Projection

/-- At one row a perturbation can set the linear coefficient to any value. -/
theorem set_slope {K : Type} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (P : BoundedPolynomial K k) (x a : K) :
    ∃ Q : BoundedPolynomial K k, Q.val.eval x = P.val.eval x ∧ Q.val.coeff 1 = a := by
  let R := C (a-P.val.coeff 1) * (X-C x)
  have bound : R.natDegree ≤ k := (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C];exact hk)
  refine ⟨⟨P.val+R,(natDegree_add_le _ _).trans (max_le P.property bound)⟩,?_,?_⟩
  · simp [R]
  · change (P.val + C (a-P.val.coeff 1) * (X-C x)).coeff 1 = a
    rw [coeff_add,coeff_C_mul,coeff_sub]
    simp

theorem hidden {K : Type} [Field K] {k : ℕ} (hk : 1 ≤ k) (bit : K → Bool)
    (onto : Function.Surjective bit) (x : K) :
    ¬ ∃ read : K → Bool, ∀ P : BoundedPolynomial K k, read (P.val.eval x) = bit (P.val.coeff 1) := by
  rintro ⟨read,h⟩
  let P : BoundedPolynomial K k := ⟨0,by simp⟩
  obtain ⟨a,ha⟩ := onto (!(read (P.val.eval x)))
  obtain ⟨Q,hx,hq⟩ := set_slope hk P x a
  have he := h Q
  rw [hx,hq,ha] at he
  cases t : read (P.val.eval x) <;> rw [t] at he <;> contradiction

theorem two_rows {K : Type} [Field K] {x y : K} (hxy : x ≠ y)
    (P Q : BoundedPolynomial K 1) (hx : P.val.eval x = Q.val.eval x)
    (hy : P.val.eval y = Q.val.eval y) : P = Q := by
  classical
  have hcard : ({x,y} : Finset K).card = 2 := by simp [hxy]
  have lt (P : BoundedPolynomial K 1) : P.val.degree < ({x,y} : Finset K).card :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (P.property.trans_lt (show 1 < ({x,y} : Finset K).card by rw [hcard];decide)))
  apply Subtype.ext
  apply eq_of_degrees_lt_of_eval_finset_eq {x,y} (lt P) (lt Q)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

def bitAt (i : Bool) (x : Bool × Bool) : Bool := if i then x.2 else x.1

private theorem three : ∀ i : Bool, ∀ a b c : Bool × Bool,
    bitAt i a = bitAt i b → bitAt i a = bitAt i c → a = b ∨ a = c ∨ b = c := by decide

/-- Three equal symbols defeat both bit positions in every labeling. -/
theorem three_prevent {A K : Type} (symbol : A → K)
    (trip : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ symbol a = symbol b ∧ symbol a = symbol c)
    (e : A ≃ Bool × Bool) (i : Bool) :
    ¬ ∃ read : K → Bool, ∀ a, read (symbol a) = bitAt i (e a) := by
  rintro ⟨read,h⟩
  obtain ⟨a,b,c,ab,ac,bc,eab,eac⟩ := trip
  rcases three i (e a) (e b) (e c) (by rw [← h,← h,eab]) (by rw [← h,← h,eac]) with t | t | t
  · exact ab (e.injective t)
  · exact ac (e.injective t)
  · exact bc (e.injective t)

#print axioms Andreev.FullRows.set_slope
#print axioms Andreev.FullRows.hidden
#print axioms Andreev.FullRows.two_rows
#print axioms Andreev.FullRows.three_prevent

end Andreev.FullRows
