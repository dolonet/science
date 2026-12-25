/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-
Adapted from HexECPPTheory/Soundness.lean, revision 0a6f2d3b.
The binary replay is unchanged. For these certificates an elementary
point count suffices, so no Hasse bound is imported. See LICENSE-APACHE.
-/
module
public import HexECPPTheory.Reduction
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Wagstaff

open Hex.ECPP WeierstrassCurve

/-- An affine abscissa determines a point up to sign. Encode a point by
its abscissa (or infinity) and a bit identifying one of the two signs. -/
private theorem pointBound {K : Type} [Field K] [Fintype K]
    (W : WeierstrassCurve.Affine K) [Fintype W.Point] :
    Fintype.card W.Point ≤ (Fintype.card K + 1) * 2 := by
  classical
  let f : W.Point → Option K
    | .zero => none
    | .some x _ _ => some x
  have fiber (P Q : W.Point) (h : f P = f Q) : P = Q ∨ P = -Q := by
    apply WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
    cases P <;> cases Q <;> simp_all [f]
  let g := Function.invFun f
  let code := fun P => (f P, decide (P = g (f P)))
  have unique (P : W.Point) : P = g (f P) ∨ P = -g (f P) :=
    fiber P _ (Function.invFun_eq ⟨P, rfl⟩).symm
  have inj : Function.Injective code := by
    intro P Q h
    obtain ⟨he, hb⟩ := Prod.mk.inj h
    have hu := unique P
    have hv := unique Q
    rw [he] at hu hb
    grind
  simpa using Fintype.card_le_of_injective code inj

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (HexArith.bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ HexArith.bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ HexArith.bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (HexArith.lt_two_pow_bitLength q)] using hrep

/-- One step of an auxiliary certificate. The child prime exceeds
twice the square root of the subject plus two. -/
theorem primeStep {n a b x y discrInv q : ℕ} {inverses : List ℕ}
    (hq : q.Prime)
    (h : checkStep n a b x y discrInv inverses q = true)
    (hsize : Nat.blt (4 * n) ((q - 2)^2) = true) : n.Prime := by
  obtain ⟨hn3, hmod, _, _, hcurve, hdisc, _, hreplay⟩ := checkStep_facts h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpDiv : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  let : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hpDiv hmod
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic hpPrime hp3 hpDiv hdisc
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hpPrime hp3 hpDiv hdisc hcurve
  have hzero : q • P = 0 := replay_zero hpDiv (by omega) _ P hP hreplay
  classical
  let C := (shortCurve p a b).toAffine
  let : Fintype C.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // C.Nonsingular xy.1 xy.2}) C.nonsingularPointEquiv.symm
  let : Fact q.Prime := ⟨hq⟩
  have horder : addOrderOf P = q := addOrderOf_eq_prime hzero hP0
  have hle : q ≤ Fintype.card C.Point :=
    by rw [← horder]; exact Nat.le_of_dvd Fintype.card_pos addOrderOf_dvd_card
  have hc := pointBound C
  rw [ZMod.card] at hc
  replace hsize := Nat.blt_eq.mp hsize
  have hq' : q - 2 ≤ 2*p := by omega
  nlinarith [Nat.mul_self_le_mul_self hq']

end Wagstaff
