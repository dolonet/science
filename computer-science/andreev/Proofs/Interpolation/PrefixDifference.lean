import PrefixRows
import PrefixRadix
import PrefixDigits

namespace Andreev.Signs

open Andreev.Bit DG285.Membership.FieldInput Polynomial Finset

/-- Only one partially occupied digit contributes to growth under subtraction. -/
theorem prefix_difference {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) {M : ℕ} (hm : 0 < M) (hq : M < Q f) :
    let S := prefixRows (Numbering.ofEquiv (index f monic)) M
    S.card = M ∧ M ≤ (differences S).card ∧ (differences S).card < 3*M := by
  classical
  intro S
  have count : S.card = M := prefix_card _ hq.le
  refine ⟨count, count.symm.le.trans (differences_card S), ?_⟩
  obtain ⟨j,n,jh,size,digits_le⟩ := prefix_radix (Fact.out : p.Prime).two_le hm hq
  let code := Fin (2*n+1) × (Fin j → ZMod p)
  let data (c : code) (i : Fin f.natDegree) : ZMod p :=
    if e : i.val < j then c.2 ⟨i.val,e⟩
    else if i.val = j then (c.1.val : ZMod p) - (n : ZMod p) else 0
  let basis := (AdjoinRoot.powerBasisAux' monic).equivFun
  let decode (c : code) := basis.symm (data c)
  have covers : differences S ⊆ univ.image decode := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_differences S x).mp hx
    let ia := (index f monic).symm a
    let ib := (index f monic).symm b
    have la : ia.val < M := (mem_prefix _ _ _).mp ha
    have lb : ib.val < M := (mem_prefix _ _ _).mp hb
    obtain ⟨ua,va⟩ := digits_le _ la
    obtain ⟨ub,vb⟩ := digits_le _ lb
    obtain ⟨v,t,e⟩ := prefix_digits jh ia ib ua ub va vb
    refine mem_image.mpr ⟨(t,v), mem_univ _, ?_⟩
    have row (z : AdjoinRoot f) :
        basis z = DG285.Membership.FieldInput.digits p f.natDegree ((index f monic).symm z) := by
      change basis z = DG285.Membership.FieldInput.digits p f.natDegree ((DG285.Membership.FieldInput.digits p f.natDegree).symm (basis z))
      rw [Equiv.apply_symm_apply]
    apply basis.injective
    rw [map_sub, row a, row b]
    change basis (basis.symm (data (t,v))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun i => (e i).symm
  have total : (univ : Finset code).card = (2*n+1)*p^j := by
    simp [code, Fintype.card_fun, ZMod.card]
  exact ((card_le_card covers).trans card_image_le).trans_lt (total.trans_lt size)

#print axioms prefix_difference

end Andreev.Signs
