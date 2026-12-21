import EndToEnd
import Mathlib.FieldTheory.Finite.GaloisField

/-! No externally supplied subfield or embedding.  We use splitting fields
over ZMod p.  The map is a mathematical choice, not a basis algorithm. -/
namespace DG29
open Polynomial DG285.Plane
noncomputable section

theorem tower_divisor {R : Type*} [CommRing R] (x : R) (a e : ℕ) :
    x ^ a - x ∣ x ^ (a ^ e) - x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    have h := ih.trans (sub_dvd_pow_sub_pow (x ^ (a ^ e)) x a)
    convert dvd_add h (dvd_refl (x ^ a - x)) using 1
    ring

variable (p : ℕ) [hp : Fact p.Prime] (m e : ℕ)

/-- Embedding of the canonical size p^m field into any field of order p^(m*e). -/
def subfieldMap {K : Type} [Field K] [Fintype K] [CharP K p]
    (h : Fintype.card K = p ^ (m*e)) : GaloisField p m →+* K := by
  letI : Algebra (ZMod p) K := ZMod.algebra _ _
  have hn : m*e ≠ 0 := by
    intro he
    have := Fintype.one_lt_card (α := K)
    rw [h,he,pow_zero] at this
    exact (lt_irrefl _ this)
  have hs := GaloisField.splits_X_pow_card_sub_X p (K := K)
  rw [h] at hs
  have hd : (X ^ (p ^ m) - X : (ZMod p)[X]) ∣ X ^ (p ^ (m*e)) - X := by
    rw [pow_mul]
    exact tower_divisor X (p ^ m) e
  have split := splits_of_splits_of_dvd _ (FiniteField.X_pow_card_pow_sub_X_ne_zero
    (ZMod p) hn hp.out.one_lt) hs hd
  exact (IsSplittingField.lift (GaloisField p m) _ split).toRingHom

/-- All input parameters for the unoptimized fourth-power grid. -/
def gridParams {K : Type} [Field K] [Fintype K] [CharP K p]
    (h : Fintype.card K = (p^m)^4) {s b : ℕ} (hm : m ≠ 0)
    (bound : p^m ≤ 2^b) (large : 8*(s-1) < p^m)
    (margin : 16*b*(s-1)^2 < (p^m)^2) :
    Parameters (GaloisField p m) K s where
  emb := subfieldMap p m 4 (by rw [h, pow_mul])
  p := p
  m := m
  prime := hp.out
  characteristic := CharP.cast_eq_zero K p
  base := GaloisField.card p m hm
  extension := by rw [h, GaloisField.card p m hm]
  b := b
  upper := by rw [GaloisField.card p m hm]; exact bound
  large := by rw [GaloisField.card p m hm]; exact large
  margin := by rw [GaloisField.card p m hm]; exact margin

#print axioms tower_divisor
#print axioms subfieldMap
#print axioms gridParams
end
end DG29
