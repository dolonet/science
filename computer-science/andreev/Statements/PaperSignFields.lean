import SignRows
import PresentField

namespace Andreev.Paper

open Andreev.Signs Andreev.Network Andreev.Bit DG285.Membership.FieldInput

/-- Transport the small difference set from a polynomial presentation.
The sign estimate itself is applied to polynomials over K. -/
theorem sign_fields {K : Type} [Field K] [Fintype K] (odd : Odd (Fintype.card K))
    {d : ℕ} (pos : 0 < d) (small : 2 * (d : ℝ) ≤ Real.sqrt (Fintype.card K) / 100) :
    let M := ⌈16 * (d : ℝ) * Real.sqrt (Fintype.card K)⌉₊
    ∃ R : Finset K, M ≤ R.card ∧ R.card < 3 * M ∧ Detects R d := by
  classical
  intro M
  obtain ⟨p,hp,f,hf,monic,card,⟨e⟩⟩ := present_field K
  letI : Fact p.Prime := hp
  letI : Fact (Irreducible f) := hf
  have hc : ringChar K ≠ 2 := by
    intro he
    have hz : ((2 : ℕ) : AdjoinRoot f) = 0 := by
      apply e.injective
      rw [map_natCast, map_zero]
      exact (ringChar.spec K 2).mpr (by rw [he])
    letI : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap' (ZMod p) (AdjoinRoot f) p
    have htwo := (CharP.cast_eq_zero_iff (AdjoinRoot f) p 2).mp hz
    have eq := Nat.le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) htwo) hp.out.two_le
    rw [← card] at odd
    have even : Even p := eq.symm ▸ even_two
    exact Nat.odd_iff_not_even.mp odd (even.pow_of_ne_zero hf.out.natDegree_pos.ne')
  have size : 100 * ((2 * d : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨lo,hi,_⟩ := sign_size (show 2 ≤ Fintype.card K from Fintype.one_lt_card) pos size
  let S := prefixRows (Numbering.ofEquiv (index f monic)) M
  obtain ⟨cnt,low,high⟩ := prefix_difference f monic (M := M) lo (by rw [card]; exact hi)
  let T := S.map e.toEquiv.toEmbedding
  have eq : differences T = (differences S).map e.toEquiv.toEmbedding := by
    ext z
    rw [mem_differences, Finset.mem_map]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      exact ⟨u-v,(mem_differences S _).mpr ⟨u,hu,v,hv,rfl⟩,map_sub e _ _⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_differences S _).mp ha
      exact ⟨e u, Finset.mem_map.mpr ⟨u,hu,rfl⟩,e v, Finset.mem_map.mpr ⟨v,hv,rfl⟩,(map_sub e _ _).symm⟩
  have cardT : T.card = M := (Finset.card_map _).trans cnt
  have cardR : (differences T).card = (differences S).card := by rw [eq, Finset.card_map]
  refine ⟨differences T,by rw [cardR]; exact low,by rw [cardR]; exact high,?_⟩
  intro H ne deg bad
  have width : 16 * (d : ℝ) * Real.sqrt (Fintype.card K) ≤ T.card := by
    rw [cardT]
    exact Nat.le_ceil _
  obtain ⟨⟨a,ha,b,hb,sq⟩,⟨x,hx,y,hy,ns⟩⟩ := both_signs hc H ne pos deg size T width bad
  exact ⟨⟨a-b,(mem_differences T _).mpr ⟨a,ha,b,hb,rfl⟩,sq⟩,
    ⟨x-y,(mem_differences T _).mpr ⟨x,hx,y,hy,rfl⟩,ns⟩⟩

#print axioms sign_fields

end Andreev.Paper
