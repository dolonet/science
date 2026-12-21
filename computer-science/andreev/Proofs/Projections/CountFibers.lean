import WordCuts

namespace Andreev.Cuts

open scoped BigOperators

theorem count_fibers {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
    (tag : (V → Bool) → R) (n : ℕ) (size : Fintype.card V = 6*n)
    (fixed : ∀ a : V → Bool, ∃ S : Finset V, 2*n ≤ S.card ∧
      ∀ b : V → Bool, tag a = tag b → ∀ i ∈ S, a i = b i) :
    2^(6*n) ≤ Fintype.card R * 2^(4*n) := by
  classical
  have fiber_bound (r : R) : Fintype.card {b // tag b = r} ≤ 2^(4*n) := by
    by_cases nonempty : Nonempty {b // tag b = r}
    · obtain ⟨a⟩ := nonempty
      obtain ⟨S, large, agrees⟩ := fixed a.val
      let restrict (b : {b // tag b = r}) (i : ↥(Sᶜ : Finset V)) := b.val i.val
      have injective : Function.Injective restrict := by
        intro b c equal
        apply Subtype.ext
        funext i
        by_cases inside : i ∈ S
        · exact (agrees b.val (a.property.trans b.property.symm) i inside).symm.trans
            (agrees c.val (a.property.trans c.property.symm) i inside)
        · exact congrFun equal ⟨i, Finset.mem_compl.mpr inside⟩
      calc
        Fintype.card {b // tag b = r} ≤ Fintype.card (↥(Sᶜ : Finset V) → Bool) :=
          Fintype.card_le_of_injective restrict injective
        _ = 2^(Fintype.card V - S.card) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl]
        _ ≤ 2^(4*n) := by
          apply Nat.pow_le_pow_right (by decide)
          omega
    · letI : IsEmpty {b // tag b = r} := ⟨fun b => nonempty ⟨b⟩⟩
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
  calc
    2^(6*n) = Fintype.card (V → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, size]
    _ = ∑ r : R, Fintype.card {b // tag b = r} := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv tag)).symm
    _ ≤ ∑ _r : R, 2^(4*n) := Finset.sum_le_sum fun r _ => fiber_bound r
    _ = Fintype.card R * 2^(4*n) := by simp

end Andreev.Cuts

#print axioms Andreev.Cuts.count_fibers
