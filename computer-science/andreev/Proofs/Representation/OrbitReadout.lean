import FactorReadout

/-! From prescribed orbit geometry to a trace with readable comparisons. -/

namespace Andreev.Digits

open Polynomial Multiplicative Andreev.CubicFiber Andreev.PowerTest

variable {K E T I J : Type*} [Field K] [Field E] [Fintype K] [Fintype T]
  [Fintype I] [Fintype J]

/-- A trace on rows of K with a prescribed nonzero anchor label. -/
def HasReadout (ι : K →+* E) (x : T → K) (e : T)
    (V : Submodule (ZMod 3) (T → ZMod 3)) (b : ZMod 3) (rows : Finset K)
    (D : ℕ) : Prop :=
  ∃ (χ : Eˣ →* Multiplicative (ZMod 3)) (g : Eˣ) (W : K[X]),
    (∀ u : Eˣ, χ u = 1 ↔ ∃ v : Eˣ, u = v ^ 3) ∧ toAdd (χ g) = b ∧
    W.natDegree ≤ D ∧ (∀ t, W.eval t ≠ 0) ∧ W.eval (x e) = 1 ∧
    TraceReadout ι x e V χ W g rows D

private theorem pin_distinct {χ : Eˣ →* Multiplicative (ZMod 3)}
    {g : Eˣ} (hg : toAdd (χ g) ≠ 0) : g ≠ g⁻¹ := by
  intro hi
  have he : toAdd (χ g) = -toAdd (χ g) := by
    conv_lhs => rw [hi, map_inv, toAdd_inv]
  have h (z : Fin 3) : (show ZMod 3 from z) = -(show ZMod 3 from z) → (show ZMod 3 from z) = 0 := by
    fin_cases z <;> decide
  exact hg (h _ he)

theorem split_orbit_readout {x : T → K} (e : T)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (hq : Fintype.card K % 3 = 1) (h₂ : (2 : K) ≠ 0)
    (b : ZMod 3) (hb : b ≠ 0) (rows : Finset K) (D : ℕ) (hD : 0 < D)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    HasReadout (RingHom.id K) x e (LinearMap.range (pull left.i) ⊔
      LinearMap.range (pull right.i)) b rows D := by
  obtain ⟨χ, hχ, hsurj⟩ := exists_split_cubic_character (E := K) rfl hq
  obtain ⟨g, hg, _⟩ := hsurj b
  obtain ⟨B⟩ := factor_basis_of_character e left right (by omega) χ fun w => (hχ w).mp
  have hs := B.size
  obtain ⟨W, hw⟩ := split_readout B g (pin_distinct (χ := χ) (by rwa [hg])) h₂
    rows D hD (by omega) hsmall hsize
  exact ⟨χ, g, W, hχ, hg, hw⟩

theorem nonsplit_orbit_readout [Fintype E] {x : T → K} (ι : K →+* E) (e : T)
    (left : SideData (I := I) (ι ∘ x)) (right : SideData (I := J) (ι ∘ x))
    (hE : Fintype.card E = Fintype.card K ^ 2)
    (hq : Fintype.card K % 3 = 2) (h₂ : (2 : K) ≠ 0)
    (b : ZMod 3) (hb : b ≠ 0) (rows : Finset K) (D : ℕ) (hD : 0 < D)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    HasReadout ι x e (LinearMap.range (pull left.i) ⊔
      LinearMap.range (pull right.i)) b rows D := by
  obtain ⟨χ, hχ, hsurj⟩ := exists_nonsplit_cubic_character hE hq
  obtain ⟨g, hg, hgi⟩ := hsurj b
  have hdiv : 3 ∣ Fintype.card E - 1 := by
    have hh (q : ℕ) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      rw [Nat.mul_sub_right_distrib, one_mul, Nat.mul_add, mul_one, pow_two]
      omega
    rw [hE, hh]
    exact dvd_mul_of_dvd_right (by omega : 3 ∣ Fintype.card K + 1) _
  obtain ⟨B⟩ := factor_basis_of_character e left right hdiv χ fun w => (hχ w).mp
  have hs := B.size
  have h₂' : (2 : E) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact (map_ne_zero_iff ι ι.injective).mpr h₂
  obtain ⟨W, hw⟩ := nonsplit_readout ι hE hq B g (pin_distinct (χ := χ) (by rwa [hg]))
    hgi h₂' rows D hD (by omega) hsmall hsize
  exact ⟨χ, g, W, hχ, hg, hw⟩

#print axioms split_orbit_readout
#print axioms nonsplit_orbit_readout

end Andreev.Digits
