import CubicSides
import CubicCharacter
import CubicNormalize

/-! A family of cubic factors for a pair of orbit systems on the same rows. -/

open Polynomial Andreev.PowerTest
open scoped BigOperators

namespace Andreev.CubicFiber

variable {E T I₁ I₂ : Type*} [Field E] [Fintype T]

/-- The factor data used before distributing two copies of each irreducible
between the roots. The index set can be empty. -/
structure FactorBasis (y : T → E) (e : T) (V : Submodule (ZMod 3) (T → ZMod 3))
    (χ : Eˣ →* Multiplicative (ZMod 3)) where
  n : ℕ
  size : n < Fintype.card T
  H : Fin n → E[X]
  val : Fin n → T → Eˣ
  irred : ∀ j, Irreducible (H j)
  degree : ∀ j, (H j).degree = 3
  anchor : ∀ j, (H j).eval (y e) = 1
  eval : ∀ j t, (val j t : E) = (H j).eval (y t)
  separate : ∀ j k, Associated (H j) (H k) → j = k
  separate_map : ∀ {q : ℕ}, q % 3 = 2 → ∀ σ : E →+* E,
    (∀ x, σ x = x ^ q) → (∀ t, σ (y t) = y t) → ∀ j k, ¬Associated (H j) ((H k).map σ)
  independent : LinearIndependent (ZMod 3) (fun j t => Multiplicative.toAdd (χ (val j t)))
  expansion : ∀ δ : T → ZMod 3, δ ∈ V ↔
    ∃! c : Fin n → ZMod 3, ∀ t, δ t = δ e +
      ∑ j : Fin n, c j * Multiplicative.toAdd (χ (val j t))

variable [Fintype E] [Fintype I₁] [Fintype I₂]

theorem factor_basis_of_character {y : T → E} (e : T)
    (left : SideData (I := I₁) y) (right : SideData (I := I₂) y)
    (hdiv : 3 ∣ Fintype.card E - 1) (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ w : Eˣ, χ w = 1 → ∃ v : Eˣ, w = v ^ 3) :
    Nonempty (FactorBasis y e
      (LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i)) χ) := by
  obtain ⟨n, hn, P, u, hP, hu, hind, hexp⟩ :=
    exists_two_side_normalized_basis e left right hdiv χ hχ
  have hli : LinearIndependent (ZMod 3) (cubic_anchor_column χ u e) := hind
  have spec (j : Fin n) := cubic_anchor_normalize_spec (hP j).1 (hP j).2 (y e)
  refine ⟨⟨n, hn, fun j => cubic_anchor_normalize (P j) (y e), cubic_anchor_unit u e,
    fun j => (spec j).1, fun j => (spec j).2.1, fun j => (spec j).2.2,
    coe_cubic_anchor_unit hu e, fun _ _ => cubic_anchor_eq_index_of_associated hu hli,
    fun hq σ hσ hy => cubic_anchor_normalize_not_associated_map hu hli hq σ hσ hy,
    ?_, ?_⟩⟩
  · simp only [toAdd_cubic_anchor_unit]
    exact hli
  · simp only [toAdd_cubic_anchor_unit]
    exact hexp

/-- Both the character and the factors are obtained from the orbit data.
The character can be prescribed instead using factor_basis_of_character. -/
theorem exists_factor_basis {y : T → E} (e : T)
    (left : SideData (I := I₁) y) (right : SideData (I := I₂) y)
    (hdiv : 3 ∣ Fintype.card E - 1) :
    ∃ χ : Eˣ →* Multiplicative (ZMod 3),
      (∀ w : Eˣ, χ w = 1 ↔ ∃ v : Eˣ, w = v ^ 3) ∧
      Function.Surjective (fun w => Multiplicative.toAdd (χ w)) ∧
      Nonempty (FactorBasis y e
        (LinearMap.range (pull left.i) ⊔ LinearMap.range (pull right.i)) χ) := by
  obtain ⟨χ, hχ, hsurj⟩ := exists_cubic_character hdiv
  exact ⟨χ, hχ, hsurj, factor_basis_of_character e left right hdiv χ fun w => (hχ w).mp⟩

#print axioms factor_basis_of_character
#print axioms exists_factor_basis

end Andreev.CubicFiber
