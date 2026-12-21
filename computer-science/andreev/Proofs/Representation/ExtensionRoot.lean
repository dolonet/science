import AllValues
import BuildField
import ModulusTime
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

/-- The prescribed field of square order contains a root of the input modulus. -/
theorem exists_extension_root {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (hm : f.Monic) (E : Type) [Field E] [Fintype E]
    [CharP E p] (φ : ZMod p →+* E) (h : Fintype.card E = (Q f)^2) :
    ∃ a : E, Polynomial.eval₂ φ a f = 0 := by
  let K := AdjoinRoot f
  letI : Fintype K := Fintype.ofEquiv (Fin (Q f)) (index f hm)
  have hK : Fintype.card K = Q f := (Fintype.card_congr (index f hm)).symm.trans (Fintype.card_fin _)
  letI : Algebra (ZMod p) E := ZMod.algebra _ _
  let q := Fintype.card K
  have hdvd : (X ^ q - X : (ZMod p)[X]) ∣ X ^ q ^ 2 - X := by
    have hpow := sub_dvd_pow_sub_pow (X ^ q : (ZMod p)[X]) X q
    convert dvd_add hpow (dvd_refl (X ^ q - X : (ZMod p)[X])) using 1
    rw [pow_two, pow_mul]
    ring
  have hne : (X ^ q ^ 2 - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
      Fintype.one_lt_card
  have hsplit : Splits (algebraMap (ZMod p) E) (X ^ q ^ 2 - X) := by
    have hE : Fintype.card E = q ^ 2 := by rw [h, show q = Q f from hK]
    rw [← hE]
    exact (FiniteField.isSplittingField_sub E (ZMod p)).splits
  have hsplit' := splits_of_splits_of_dvd (algebraMap (ZMod p) E) hne hsplit hdvd
  let ι : K →ₐ[ZMod p] E := IsSplittingField.lift K (X ^ q - X) hsplit'
  have hφ : ι.toRingHom.comp (AdjoinRoot.of f) = φ := by
    apply RingHom.ext
    intro x
    let ψ := ι.toRingHom.comp (AdjoinRoot.of f)
    change ψ x = φ x
    calc
      ψ x = ψ (x.val : ZMod p) := congrArg ψ (ZMod.natCast_zmod_val x).symm
      _ = φ (x.val : ZMod p) := by rw [map_natCast, map_natCast]
      _ = φ x := congrArg φ (ZMod.natCast_zmod_val x)
  refine ⟨ι (AdjoinRoot.root f), ?_⟩
  simpa only [hφ, AdjoinRoot.eval₂_root, map_zero] using
    (hom_eval₂ f (AdjoinRoot.of f) ι.toRingHom (AdjoinRoot.root f)).symm

/-- Evaluation at a root intertwines the quotient numbering with extension arithmetic. -/
theorem root_embedding {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (hm : f.Monic) (E : Type) [Field E] [Fintype E]
    [CharP E p] (φ : ZMod p →+* E) (a : E) (ha : Polynomial.eval₂ φ a f = 0) :
    ∃ ι : AdjoinRoot f →+* E, ∀ j, ι (index f hm j) =
      Polynomial.eval₂ φ a (representative (DG285.Membership.FieldInput.digits p f.natDegree j)) := by
  refine ⟨AdjoinRoot.lift φ a ha, ?_⟩
  intro j
  rw [index_eq_mk, AdjoinRoot.lift_mk]

#print axioms exists_extension_root
#print axioms root_embedding

end Andreev.Bit
