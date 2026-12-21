import SignSize
import PrefixDifference
import BothSigns

namespace Andreev.Signs

open Andreev.Bit DG285.Membership.FieldInput Polynomial

noncomputable def signRows {K : Type} [Field K] (z : Numbering K) (d : ℕ) :=
  differences (prefixRows z ⌈16 * (d : ℝ) * Real.sqrt z.size⌉₊)

def Detects {K : Type} [Field K] (R : Finset K) (d : ℕ) : Prop :=
  ∀ H : K[X], H ≠ 0 → H.natDegree ≤ d →
    (¬∃ (c : K) (G : K[X]), c ≠ 0 ∧ H = C c * G^2) →
    (∃ x ∈ R, H.eval x ≠ 0 ∧ IsSquare (H.eval x)) ∧ (∃ x ∈ R, ¬IsSquare (H.eval x))

/-- The selected difference set works for all polynomials at this degree. -/
theorem sign_rows {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (hc : ringChar (AdjoinRoot f) ≠ 2)
    {d : ℕ} (hd : 0 < d) (small : 100 * ((2*d : ℕ) : ℝ) ≤ Real.sqrt (Q f)) :
    let M := ⌈16 * (d : ℝ) * Real.sqrt (Q f)⌉₊
    let R := signRows (Numbering.ofEquiv (index f monic)) d
    M ≤ R.card ∧ R.card < 3*M ∧ Detects R d := by
  letI : Fintype (AdjoinRoot f) := residueFintype f monic
  have card : Fintype.card (AdjoinRoot f) = Q f := card_residue _ _
  have two : 2 ≤ Q f := card ▸ Fintype.one_lt_card
  obtain ⟨pos, below, _⟩ := sign_size two hd small
  obtain ⟨eq, low, high⟩ := prefix_difference f monic pos below
  intro M R
  let S := prefixRows (Numbering.ofEquiv (index f monic)) M
  refine ⟨low, high, ?_⟩
  intro H ne deg bad
  have size : 16 * (d : ℝ) * Real.sqrt (Fintype.card (AdjoinRoot f)) ≤ S.card := by
    rw [card, show S.card = M from eq]
    exact Nat.le_ceil _
  obtain ⟨⟨a,ha,b,hb,v⟩,⟨x,hx,y,hy,w⟩⟩ :=
    both_signs hc H ne hd deg (by rwa [card]) S size bad
  exact ⟨⟨a-b, (mem_differences S _).mpr ⟨a,ha,b,hb,rfl⟩,v⟩,
    ⟨x-y, (mem_differences S _).mpr ⟨x,hx,y,hy,rfl⟩,w⟩⟩

#print axioms sign_rows

end Andreev.Signs
