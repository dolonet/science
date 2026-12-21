import CubicRows
import CubicBasis

open Polynomial
open scoped BigOperators

namespace Andreev.CubicFiber

variable {E T I₁ I₂ : Type*} [Field E] [Fintype E] [Fintype I₁] [Fintype I₂]

/-- The representatives, row assignments and degree bound for one side of the graph. -/
structure SideData {I : Type*} [Fintype I] (y : T → E) where
  a : E
  a_ne_zero : a ≠ 0
  x : I → E
  x_ne_zero : ∀ k, x k ≠ 0
  x_ne_pole : ∀ k, x k ≠ a
  moved : ∀ k, tau a (x k) ≠ x k
  distinct_orbits : ∀ k l,
    (x k = x l ∨ x k = tau a (x l) ∨ x k = tau a (tau a (x l))) → k = l
  i : T → I
  row_orbit : ∀ j, y j = x (i j) ∨ y j = tau a (x (i j)) ∨
    y j = tau a (tau a (x (i j)))
  c : ℕ
  d : ℕ
  degree_eq : d = 3 * c
  c_pos : 0 < c
  degree_le : 2 * Fintype.card I ≤ d
  degree_small : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card E)

/-- The irreducible cubic columns on the two sides span the sum of the spaces
of labels pulled back from each side's orbits. -/
theorem two_side_columns_span {y : T → E}
    (left : SideData (I := I₁) y) (right : SideData (I := I₂) y)
    (hdiv : 3 ∣ Fintype.card E - 1) (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3) :
    ∃ (S₁ S₂ : Finset E) (P : S₁ ⊕ S₂ → E[X]) (u : S₁ ⊕ S₂ → T → Eˣ),
      (∀ j, Irreducible (P j) ∧ (P j).degree = 3) ∧
      (∀ j t, (u j t : E) = (P j).eval (y t)) ∧
      Submodule.span (ZMod 3)
          (Set.range fun (j : S₁ ⊕ S₂) (t : T) => Multiplicative.toAdd (χ (u j t))) =
        LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i) := by
  obtain ⟨S₁, hirred₁, u₁, hu₁, hspan₁⟩ :=
    row_columns_span left.a_ne_zero left.x left.x_ne_zero left.x_ne_pole left.moved
      left.distinct_orbits left.i y left.row_orbit hdiv left.degree_eq left.c_pos
      left.degree_le left.degree_small χ hχ
  obtain ⟨S₂, hirred₂, u₂, hu₂, hspan₂⟩ :=
    row_columns_span right.a_ne_zero right.x right.x_ne_zero right.x_ne_pole right.moved
      right.distinct_orbits right.i y right.row_orbit hdiv right.degree_eq right.c_pos
      right.degree_le right.degree_small χ hχ
  let P₁ (j : S₁) := Q left.a (j : E)
  let P₂ (j : S₂) := Q right.a (j : E)
  let u := Sum.elim u₁ u₂
  refine ⟨S₁, S₂, Sum.elim P₁ P₂, u, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | inl t => exact ⟨hirred₁ t t.property, degree_Q _ _⟩
    | inr t => exact ⟨hirred₂ t t.property, degree_Q _ _⟩
  · intro j t
    cases j with
    | inl j => exact hu₁ j t
    | inr j => exact hu₂ j t
  · have hcol : (fun (j : S₁ ⊕ S₂) (t : T) => Multiplicative.toAdd (χ (u j t))) =
        Sum.elim (fun (j : S₁) (t : T) => Multiplicative.toAdd (χ (u₁ j t)))
          (fun (j : S₂) (t : T) => Multiplicative.toAdd (χ (u₂ j t))) := by
      funext j
      cases j <;> rfl
    rw [hcol, Set.Sum.elim_range, Submodule.span_union, hspan₁, hspan₂]

/-- A constant and normalized cubic-character columns give unique coordinates
on the sum of the two orbit-label spaces. -/
theorem exists_two_side_normalized_basis [Fintype T] {y : T → E} (e : T)
    (left : SideData (I := I₁) y) (right : SideData (I := I₂) y)
    (hdiv : 3 ∣ Fintype.card E - 1) (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3) :
    ∃ n < Fintype.card T, ∃ (P : Fin n → E[X]) (u : Fin n → T → Eˣ),
      (∀ j, Irreducible (P j) ∧ (P j).degree = 3) ∧
      (∀ j t, (u j t : E) = (P j).eval (y t)) ∧
      let f (j : Fin n) (t : T) := Multiplicative.toAdd (χ (u j t))
      LinearIndependent (ZMod 3) (fun j => normCol e (f j)) ∧
      ∀ δ : T → ZMod 3,
        δ ∈ LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i) ↔
          ∃! c : Fin n → ZMod 3, ∀ t, δ t = δ e + ∑ j : Fin n, c j * normCol e (f j) t := by
  classical
  obtain ⟨S₁, S₂, P, u, hirred, hu, hspan⟩ := two_side_columns_span left right hdiv χ hχ
  let f (j : S₁ ⊕ S₂) (t : T) := Multiplicative.toAdd (χ (u j t))
  change Submodule.span (ZMod 3) (Set.range f) = _ at hspan
  have hone : (1 : T → ZMod 3) ∈ Submodule.span (ZMod 3) (Set.range f) := by
    rw [hspan]
    exact Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨1, rfl⟩)
  obtain ⟨s, hind, hcard, hcoord⟩ := exists_normalized_column_basis e f hone
  let n := Fintype.card s
  let ix : Fin n ≃ s := (Fintype.equivFin s).symm
  refine ⟨n, ?_, (fun j => P (ix j)), (fun j t => u (ix j) t),
    (fun j => hirred (ix j)), (fun j t => hu (ix j) t), ?_, ?_⟩
  · simpa only [n, Fintype.card_coe] using hcard
  · change LinearIndependent (ZMod 3) ((fun j : s => normCol e (f j)) ∘ ix)
    exact (linearIndependent_equiv ix).mpr hind
  · intro δ
    change δ ∈ LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i) ↔
      ∃! c : Fin n → ZMod 3, ∀ t, δ t = δ e + ∑ j : Fin n, c j * normCol e (f (ix j)) t
    rw [← hspan, hcoord]
    let coeff : (Fin n → ZMod 3) ≃ (s → ZMod 3) := Equiv.arrowCongr ix (Equiv.refl _)
    rw [coeff.bijective.existsUnique_iff]
    have hsum (c : Fin n → ZMod 3) (t : T) :
        (∑ j : s, coeff c j * normCol e (f j) t) =
          ∑ j : Fin n, c j * normCol e (f (ix j)) t := by
      rw [← ix.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      simp [coeff]
    simp only [hsum]

#print axioms SideData
#print axioms two_side_columns_span
#print axioms exists_two_side_normalized_basis

end Andreev.CubicFiber
