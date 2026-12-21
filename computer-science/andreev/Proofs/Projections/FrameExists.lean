import BitFrame

namespace Andreev.Bit

open DG29.TraceControls

theorem BitFrame.exists_frame (F : Type) [Field F] [Fintype F] [Algebra Bit F]
    {m : ℕ} (card : Fintype.card F = 2 ^ m) : Nonempty (BitFrame F m) := by
  classical
  letI : Module.Finite Bit F := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  obtain ⟨alpha, htop⟩ := Field.exists_primitive_element_of_finite_top Bit F
  let p := IntermediateField.adjoin.powerBasis (K := Bit)
    (IsIntegral.of_finite Bit alpha)
  let e := (IntermediateField.equivOfEq htop).trans (IntermediateField.topEquiv : _ ≃ₐ[Bit] F)
  let b := p.basis.map e.toLinearEquiv
  have rank : FiniteDimensional.finrank Bit F = m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, card] using (card_eq_pow_finrank (K := Bit) (V := F)).symm
  have dim : p.dim = m := by
    rw [← rank, FiniteDimensional.finrank_eq_card_basis b, Fintype.card_fin]
  rw [← dim]
  refine ⟨⟨alpha, b.equivFun, ?_⟩⟩
  intro i j
  have hp : b i = alpha ^ i.val := by
    change e.toLinearEquiv (p.basis i) = _
    rw [p.basis_eq_pow, AlgEquiv.toLinearEquiv_apply, map_pow]
    rfl
  change b.equivFun (alpha ^ i.val) j = _
  rw [← hp, b.equivFun_self]
  simp only [eq_comm]

end Andreev.Bit

#print axioms Andreev.Bit.BitFrame.exists_frame
