import DigitProjection

open DG285.Membership.FieldInput Andreev.Bit

namespace Andreev.Signs

theorem prefix_digits {p h j n : ℕ} [Fact p.Prime] (jh : j < h)
    (a b : Fin (p ^ h)) (ha : a.val / p ^ j ≤ n) (hb : b.val / p ^ j ≤ n)
    (la : a.val < p ^ (j + 1)) (lb : b.val < p ^ (j + 1)) :
    ∃ (v : Fin j → ZMod p) (t : Fin (2 * n + 1)), ∀ i : Fin h,
      digits p h a i - digits p h b i =
        if e : i.val < j then v ⟨i.val, e⟩
        else if i.val = j then (t.val : ZMod p) - (n : ZMod p) else 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have digit_cast (c : Fin (p ^ h)) (i : Fin h) :
      digits p h c i = ((c.val / p ^ i.val : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_zmod_val (digits p h c i), digit_value, ZMod.natCast_mod]
  have hsub : b.val / p ^ j ≤ a.val / p ^ j + n :=
    hb.trans (Nat.le_add_left n _)
  refine ⟨fun i => digits p h a ⟨i.val, i.isLt.trans jh⟩ -
                   digits p h b ⟨i.val, i.isLt.trans jh⟩,
          ⟨a.val / p ^ j + n - b.val / p ^ j, by
            calc
              _ ≤ a.val / p ^ j + n := Nat.sub_le _ _
              _ ≤ n + n := Nat.add_le_add_right ha n
              _ < 2 * n + 1 := by omega⟩, ?_⟩
  intro i
  split_ifs with hlow heq
  · rfl
  · simp only [digit_cast, heq, Nat.cast_sub hsub, Nat.cast_add]
    ring
  · have hpow : p ^ (j + 1) ≤ p ^ i.val :=
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    simp [digit_cast, Nat.div_eq_of_lt (la.trans_le hpow),
      Nat.div_eq_of_lt (lb.trans_le hpow)]

#print axioms Andreev.Signs.prefix_digits

end Andreev.Signs
