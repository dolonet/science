import CubicPool

open Polynomial Andreev.CubicFiber Andreev.PowerTest

namespace Andreev.Bit

/-- Package selected independent character columns as anchor-normalized cubic factors. -/
theorem packFactors {E T C : Type} [Field E] [Fintype T] [Fintype C] {n : ℕ}
    (y : T → E) (e : T) (P : C → E[X])
    (χ : Eˣ →* Multiplicative (ZMod 3)) (V : Submodule (ZMod 3) (T → ZMod 3))
    (hP : ∀ c, Irreducible (P c) ∧ (P c).degree = 3)
    (hone : (1 : T → ZMod 3) ∈ V)
    (span : Submodule.span (ZMod 3) (Set.range (rawColumn P χ y)) = V)
    (ix : Fin n → C)
    (hind : LinearIndependent (ZMod 3) (fun j => normCol e (rawColumn P χ y (ix j))))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun j => normCol e (rawColumn P χ y (ix j)))) =
      Submodule.span (ZMod 3) (Set.range (normCol e ∘ rawColumn P χ y))) :
    ∃ B : FactorBasis y e V χ, B.n = n ∧ ∀ (j : Fin B.n) (k : Fin n), j.val = k.val →
      B.H j = cubic_anchor_normalize (P (ix k)) (y e) := by
  let Q : Fin n → E[X] := P ∘ ix
  have hQ (j : Fin n) : Irreducible (Q j) ∧ (Q j).degree = 3 := hP (ix j)
  have hne (j : Fin n) (t : T) : (Q j).eval (y t) ≠ 0 := by
    intro hz
    have hdeg := degree_eq_one_of_irreducible_of_root (hQ j).1 hz
    rw [(hQ j).2] at hdeg
    exact (by decide : (3 : WithBot ℕ) ≠ 1) hdeg
  let u (j : Fin n) (t : T) : Eˣ := Units.mk0 _ (hne j t)
  have hu (j : Fin n) (t : T) : (u j t : E) = (Q j).eval (y t) := rfl
  have hraw (j : Fin n) (t : T) :
      rawColumn P χ y (ix j) t = Multiplicative.toAdd (χ (u j t)) := by
    change charValue χ ((Q j).eval (y t)) = _
    rw [← hu j t, charValue_unit]
  have hcol : cubic_anchor_column χ u e = fun j => normCol e (rawColumn P χ y (ix j)) := by
    funext j t
    change _ = rawColumn P χ y (ix j) t - rawColumn P χ y (ix j) e
    rw [hraw, hraw, cubic_anchor_column]
  have hli : LinearIndependent (ZMod 3) (cubic_anchor_column χ u e) := hcol ▸ hind
  obtain ⟨hcard, hexp⟩ :=
    normalized_coordinates e (rawColumn P χ y) (span.symm ▸ hone) ix hind hspan
  rw [Fintype.card_fin] at hcard
  have spec (j : Fin n) := cubic_anchor_normalize_spec (hQ j).1 (hQ j).2 (y e)
  let B : FactorBasis y e V χ :=
    { n := n
      size := hcard
      H := fun j => cubic_anchor_normalize (Q j) (y e)
      val := cubic_anchor_unit u e
      irred := fun j => (spec j).1
      degree := fun j => (spec j).2.1
      anchor := fun j => (spec j).2.2
      eval := coe_cubic_anchor_unit hu e
      separate := fun _ _ => cubic_anchor_eq_index_of_associated hu hli
      separate_map := fun hq σ hσ hy => cubic_anchor_normalize_not_associated_map hu hli hq σ hσ hy
      independent := by
        simp only [toAdd_cubic_anchor_unit]
        exact hli
      expansion := by
        simpa only [toAdd_cubic_anchor_unit, hcol, ← span] using hexp }
  refine ⟨B, rfl, ?_⟩
  intro j k hjk
  have hj : (j : Fin n) = k := Fin.ext hjk
  change cubic_anchor_normalize (Q j) (y e) = cubic_anchor_normalize (Q k) (y e)
  rw [hj]

#print axioms packFactors

end Andreev.Bit
