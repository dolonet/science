import AnchorOrder
import PowerDescent
import PowerMargins
import PowerTest

/-! The ordered pair for the power test.
The local test is a value of g + 1/g, with Frobenius either fixing both
units or inverting both. The anchor need not itself be counted among the
successful rows. -/

open Polynomial DG285.SignedRecovery DG285.Sign Andreev.PowerDescent

namespace Andreev.PowerTest

variable {K E : Type*} [Field K] [Field E] [Fintype K]

/-- At least two thirds of the rows pass the local test. There is no
assumption that a nonzero discriminant value has been found among them. -/
theorem square_of_local_rows (ι : K →+* E) (W Z : K[X]) (d : K) (ν : E)
    (hd : ι d = ν ^ 2) (h₂ : (2 : E) ≠ 0)
    (rows : Finset K) {D : ℕ} (hD : 0 < D)
    (hW : W.natDegree ≤ D) (hZ : Z.natDegree ≤ D)
    (hsmall : (100 : ℝ) * ((2 * D : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card)
    (hlocal : ∀ x ∈ rows, ∃ (u : Eˣ) (v : K),
      ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ)) ∧
      ι v = ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν) :
    ∃ U : K[X], U ^ 2 = discriminant W Z d := by
  classical
  let Δ := discriminant W Z d
  by_cases hne : Δ = 0
  · exact ⟨0, by simpa [Δ] using hne.symm⟩
  have hdiv : 2 ∣ Fintype.card K - 1 := by
    have hodd : Fintype.card K % 2 ≠ 0 := by
      intro h
      have hc := FiniteField.even_card_iff_char_two.mpr h
      have hh := (ringChar.spec K 2).mpr (by rw [hc])
      apply h₂
      simpa using congrArg ι hh
    omega
  let S := rows.filter fun x => Δ.eval x ≠ 0
  have hdeg : Δ.natDegree ≤ 2 * D := discriminant_degree W Z d hW hZ
  have hrows : rows.card ≤ S.card + Δ.natDegree := count_after_removing_roots Δ hne rows
  have hbound := power_test_margin_double_degree (Q := Fintype.card K) (S := S.card)
    hD hsmall (by omega)
  have hs : ∀ x ∈ S, ∃ v : K, v ≠ 0 ∧ Δ.eval x = v ^ 2 := by
    intro x hx
    obtain ⟨hxrows, hxne⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, v, hu, hv⟩ := hlocal x hxrows
    have hvv : Δ.eval x = v ^ 2 := local_discriminant_square ι W Z d ν hd x u v hu hv
    exact ⟨v, fun h => hxne (by simp [hvv, h]), hvv⟩
  obtain ⟨U, hU⟩ := power_of_many_values Δ S le_rfl hdiv hD rfl hsmall hdeg hbound hs
  exact ⟨U, hU.symm⟩

/-- The two units have the same kind of Frobenius action. -/
def SameAction (q : ℕ) (g u : Eˣ) : Prop :=
  ((g : E) ^ q = (g : E) ∧ (u : E) ^ q = (u : E)) ∨
    ((g : E) ^ q = ↑(g⁻¹ : Eˣ) ∧ (u : E) ^ q = ↑(u⁻¹ : Eˣ))

/-- The anchor distinguishes the two summands by their values, including
in the nonsplit case. Only the sum is tested elsewhere. -/
theorem ordered_pair_of_local_tests (ι : K →+* E) (W Z : K[X])
    (e : K) (g : Eˣ) (hg : (g : E) ≠ ↑(g⁻¹ : Eˣ)) (h₂ : (2 : E) ≠ 0)
    (hw : W.eval e = 1) (hz : ι (Z.eval e) = (g : E) + ↑(g⁻¹ : Eˣ))
    (rows : Finset K) {D : ℕ} (hD : 0 < D)
    (hW : W.natDegree ≤ D) (hZ : Z.natDegree ≤ D)
    (hsmall : (100 : ℝ) * ((2 * D : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card)
    (hlocal : ∀ x ∈ rows, ∃ u : Eˣ, SameAction (Fintype.card K) g u ∧
      ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ))) :
    ∃! p : Roots (W.map ι) (Z.map ι),
      p.first.eval (ι e) = (g : E) ∧ p.second.eval (ι e) = ↑(g⁻¹ : Eˣ) := by
  obtain ⟨σ, hσ, hfix, hdesc⟩ := exists_cardFrobenius ι
  let ν : E := (g : E) - ↑(g⁻¹ : Eˣ)
  have hν : ν ≠ 0 := sub_ne_zero.mpr hg
  have aux (x : K) (hx : x ∈ rows) : ∃ (d v : K) (u : Eˣ),
      ι d = ν ^ 2 ∧ ι v = ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν ∧
      ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ)) := by
    obtain ⟨u, h, hval⟩ := hlocal x hx
    obtain ⟨d, v, hd, hv⟩ := descend_unit_discriminant ι σ hfix hdesc g u
      (W.eval x) (by rw [hσ, hσ]; exact h)
    exact ⟨d, v, u, hd, hv, hval⟩
  have hq : 0 < Fintype.card K := Fintype.card_pos
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < rows.card by omega)
  obtain ⟨d, _, _, hd, _⟩ := aux x₀ hx₀
  obtain ⟨U, hU⟩ := square_of_local_rows ι W Z d ν hd h₂ rows hD hW hZ hsmall hsize
    (by
      intro x hx
      obtain ⟨_, v, u, _, hv, hval⟩ := aux x hx
      exact ⟨u, v, hval, hv⟩)
  apply order_at_anchor (splitDiscriminant ι W Z d ν hν hd h₂ U hU) (ι e) g hg
  · rw [eval_map, eval₂_at_apply, hw, map_one]
  · rw [eval_map, eval₂_at_apply, hz]

#print axioms square_of_local_rows
#print axioms ordered_pair_of_local_tests

end Andreev.PowerTest
