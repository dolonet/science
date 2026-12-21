import SignRows

namespace Andreev.Signs

open Andreev.Bit DG285.Membership.FieldInput Polynomial

/-- Only the size and detection properties depend on the digit order. -/
def SignOrder {K : Type} [Field K] [Fintype K] (z : Numbering K) : Prop :=
  ∀ d : ℕ, 0 < d → 100 * ((2*d : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K) →
    let M := ⌈16 * (d : ℝ) * Real.sqrt (Fintype.card K)⌉₊
    let R := signRows z d
    M ≤ R.card ∧ R.card < 3*M ∧ Detects R d

theorem residue_signs {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) [Fintype (AdjoinRoot f)]
    (two : (2 : AdjoinRoot f) ≠ 0) : SignOrder (Numbering.ofEquiv (index f monic)) := by
  have hc : ringChar (AdjoinRoot f) ≠ 2 := by
    intro h
    apply two
    have eq := (ringChar.spec (AdjoinRoot f) 2).mpr (by rw [h])
    simpa using eq
  have card : Fintype.card (AdjoinRoot f) = Q f := by
    have h := Fintype.card_congr (index f monic)
    rw [Fintype.card_fin] at h
    exact h.symm
  intro d hd small
  rw [card] at small ⊢
  exact sign_rows f monic hc hd small

#print axioms SignOrder
#print axioms residue_signs

end Andreev.Signs
