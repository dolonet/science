import BlockWord

namespace Andreev.Bit

theorem reverseBlock_inj {i j h : ℕ} (hi : i < 2^h) (hj : j < 2^h)
    (he : reverseBlock h i = reverseBlock h j) : i = j := by
  induction h generalizing i j with
  | zero =>
    simp only [pow_zero] at hi hj
    omega
  | succ h ih =>
    rw [reverseBlock, reverseBlock] at he
    have hr := congrArg (fun n => n % 2^h) he
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (reverseBlock_lt _ _)] at hr
    have hb := congrArg (fun n => n / 2^h) he
    simp only [Nat.mul_add_div (pow_pos (by decide : 0 < (2 : ℕ)) _),
      Nat.div_eq_of_lt (reverseBlock_lt _ _), add_zero] at hb
    have hd := ih
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).2 (by simpa [pow_succ] using hi))
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).2 (by simpa [pow_succ] using hj)) hr
    omega

theorem blockWord_inj {d h v w i j : ℕ} (hv : v < 2^(d-h)) (hw : w < 2^(d-h))
    (hi : i < 2^h) (hj : j < 2^h)
    (he : blockWord d h v i = blockWord d h w j) : v = w ∧ i = j := by
  unfold blockWord at he
  have hp : 0 < (2 : ℕ)^(d-h) := pow_pos (by decide) _
  have hvw := congrArg (fun n => n % 2^(d-h)) he
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at hvw
  have hr := congrArg (fun n => n / 2^(d-h)) he
  simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hw, add_zero] at hr
  exact ⟨hvw, reverseBlock_inj hi hj hr⟩

/-- At each level, the path and block index give every word once. -/
noncomputable def blockEquiv {d h : ℕ} (ht : h ≤ d) :
    (Fin (2^(d-h)) × Fin (2^h)) ≃ Fin (2^d) :=
  Equiv.ofBijective
    (fun p => ⟨blockWord d h p.1.val p.2.val, blockWord_lt ht p.1.isLt p.2.val⟩) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      constructor
      · intro p q he
        obtain ⟨hv, hi⟩ := blockWord_inj p.1.isLt q.1.isLt p.2.isLt q.2.isLt
          (congrArg Fin.val he)
        exact Prod.ext (Fin.ext hv) (Fin.ext hi)
      · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
          ← pow_add, Nat.sub_add_cancel ht])

theorem blockEquiv_apply {d h : ℕ} (ht : h ≤ d) (p : Fin (2^(d-h)) × Fin (2^h)) :
    (blockEquiv ht p).val = blockWord d h p.1.val p.2.val :=
  rfl

end Andreev.Bit

#print axioms Andreev.Bit.reverseBlock_inj
#print axioms Andreev.Bit.blockWord_inj
#print axioms Andreev.Bit.blockEquiv
#print axioms Andreev.Bit.blockEquiv_apply
