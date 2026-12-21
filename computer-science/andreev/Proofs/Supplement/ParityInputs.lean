import ModularNode

namespace Andreev.Modular

private theorem flag_of_residue (a : ZMod 2) : flag 2 (decide (a = 1)) = a := by
  fin_cases a <;> decide

private theorem flag_two_injective : Function.Injective (flag 2) := by
  intro b c h
  cases b <;> cases c <;> simp_all [flag]

private def evenCompletion {n : ℕ} (tail : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (decide (-(∑ i, flag 2 (tail i)) = 1)) tail

theorem parity_card (n : ℕ) :
    Fintype.card {z : Fin (n+1) → Bool // (∑ i, flag 2 (z i)) = 0} = 2^n := by
  let e : {z : Fin (n+1) → Bool // (∑ i, flag 2 (z i)) = 0} ≃ (Fin n → Bool) :=
    { toFun := fun z i => z.val i.succ
      invFun := fun tail => ⟨evenCompletion tail, by
        rw [Fin.sum_univ_succ]
        simp [evenCompletion, flag_of_residue]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · apply flag_two_injective
          have hz := z.property
          rw [Fin.sum_univ_succ] at hz
          simpa [evenCompletion, flag_of_residue] using (eq_neg_of_add_eq_zero_left hz).symm
        · simp [evenCompletion]
      right_inv := by
        intro tail
        funext i
        simp [evenCompletion] }
  simpa [Fintype.card_fun] using Fintype.card_congr e

theorem parity_flip {n : ℕ} (z : Fin n → Bool) (hz : (∑ i, flag 2 (z i)) = 0)
    (j : Fin n) : (∑ i, flag 2 (Function.update z j (!z j) i)) ≠ 0 := by
  intro hflip
  have hoff : (∑ i in Finset.univ.erase j, flag 2 (Function.update z j (!z j) i)) =
      ∑ i in Finset.univ.erase j, flag 2 (z i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_noteq (Finset.ne_of_mem_erase hi)]
  have heq : (∑ i, flag 2 (Function.update z j (!z j) i)) = (∑ i, flag 2 (z i)) :=
    hflip.trans hz.symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hoff, Function.update_same] at heq
  have hbit := flag_two_injective (add_left_cancel heq)
  cases h : z j <;> simp [h] at hbit

end Andreev.Modular

#print axioms Andreev.Modular.parity_card
#print axioms Andreev.Modular.parity_flip
