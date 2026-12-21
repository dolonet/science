import PrimeOrbitLists

/-! Disjoint comparison lists over finite fields of characteristic other than two and three. -/

namespace Andreev.Comparison

open Polynomial Andreev.CubicFiber

theorem exists_card_sq_extension (K : Type) [Field K] [Fintype K] :
    ∃ (E : Type) (field : Field E) (finite : Fintype E),
      letI := field
      letI := finite
      Fintype.card E = Fintype.card K ^ 2 ∧ Nonempty (K →+* E) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  letI : CharP K p := hp
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨hprime⟩
  letI : Algebra (ZMod p) K := ZMod.algebra _ _
  let E := GaloisField p ((n : ℕ) * 2)
  have hn : (n : ℕ) * 2 ≠ 0 := mul_ne_zero n.ne_zero (by decide)
  have hE : Fintype.card E = Fintype.card K ^ 2 := by
    change Fintype.card (GaloisField p ((n : ℕ) * 2)) = _
    rw [GaloisField.card p _ hn, pow_mul, hcard]
  let q := Fintype.card K
  -- Divisibility of the two Frobenius polynomials supplies the embedding.
  have hdvd : (X ^ q - X : (ZMod p)[X]) ∣ X ^ q ^ 2 - X := by
    have h := sub_dvd_pow_sub_pow (X ^ q : (ZMod p)[X]) X q
    convert dvd_add h (dvd_refl (X ^ q - X : (ZMod p)[X])) using 1
    rw [pow_two, pow_mul]
    ring
  have hne : (X ^ q ^ 2 - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
      Fintype.one_lt_card
  have hsplit : Splits (algebraMap (ZMod p) E) (X ^ q ^ 2 - X) := by
    rw [← hE]
    exact (FiniteField.isSplittingField_sub E (ZMod p)).splits
  have hsplit' := splits_of_splits_of_dvd (algebraMap (ZMod p) E) hne hsplit hdvd
  let ι : K →ₐ[ZMod p] E := IsSplittingField.lift K (X ^ q - X) hsplit'
  exact ⟨E, inferInstance, inferInstance, hE, ⟨ι.toRingHom⟩⟩

/-- Prime characteristic at least five meets the two field hypotheses for comparison lists. -/
theorem field_orbit_lists_char_ge_five (K : Type) [Field K] [Fintype K]
    (p : ℕ) [CharP K p] [Fact p.Prime] (hp : 5 ≤ p) :
    (2 : K) ≠ 0 ∧ Fintype.card K % 3 ≠ 0 := by
  constructor
  · intro hz
    have hdiv := (CharP.cast_eq_zero_iff K p 2).mp (show ((2 : ℕ) : K) = 0 from hz)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  · obtain ⟨n, hprime, hcard⟩ := FiniteField.card K p
    intro hz
    have hdiv : 3 ∣ p ^ (n : ℕ) := hcard ▸ Nat.dvd_of_mod_eq_zero hz
    have h3 : Nat.Prime 3 := by decide
    have heq := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp
      (h3.dvd_of_dvd_pow hdiv)
    omega

variable {K : Type} {T I J : Type*} [Field K] [Fintype K]
  [Fintype T] [Fintype I] [Fintype J]

/-- A finite-field comparison table conditional on the placed graph, the anchor and
the stated numerical bounds. -/
theorem field_orbit_lists
    {x : T → K} (hx : Function.Injective x) (e : T)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (connected : ∀ v, Relation.ReflTransGen
      (DG285.Sign.Adjacent (tail left.i J) (head I right.i)) (tail left.i J e) v)
    (h₂ : (2 : K) ≠ 0) (h₃ : Fintype.card K % 3 ≠ 0)
    (a b : ZMod 3) (hab : a ≠ b)
    (k D : ℕ) (hk : k ≤ Fintype.card K / 3) (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K)) :
    ListTable x k left.i right.i e a b := by
  refine lists_of_colorTable hx
    (tested_to_colorTable x k left.i right.i e a b connected ?_)
  have hb : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  by_cases hsplit : Fintype.card K % 3 = 1
  · exact split_comparison_table e left right hsplit h₂ (b - a) hb
      k D hk hD hd hn hsmall
  · have hq : Fintype.card K % 3 = 2 := by omega
    obtain ⟨E, fieldE, fintypeE, hE, ⟨ι⟩⟩ := exists_card_sq_extension K
    letI := fieldE
    letI := fintypeE
    exact nonsplit_comparison_table ι e (left.map ι) (right.map ι)
      hE hq h₂ (b - a) hb k D hk hD hd hn hsmall

#print axioms exists_card_sq_extension
#print axioms field_orbit_lists_char_ge_five
#print axioms field_orbit_lists

end Andreev.Comparison
