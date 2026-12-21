import CityFrame

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

theorem digit_spill {F : Type} [Field F] [Algebra Bit F] [CharP F 2] {m d : ℕ}
    (e : BitFrame F m) (l : ℕ) {u v : Bits d} (h : Shift u v) :
    ∃ a b : Bool, digits e l v + e.alpha * digits e l u =
      scalarBit a • e.alpha^l + scalarBit b • e.alpha^(l+d) := by
  cases d with
  | zero =>
    exact ⟨false, false, by simp [digits, BitFrame.put, show scalarBit false = 0 by rfl]⟩
  | succ d =>
    refine ⟨v 0, u (Fin.last d), ?_⟩
    have move : e.alpha * digits e l u = e.put (1+l) (fun i => scalarBit (u i)) := by
      simpa only [digits, pow_one] using e.put_shift l 1 (fun i => scalarBit (u i))
    rw [move, digits, BitFrame.put, BitFrame.put, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have same :
        (∑ i : Fin d, scalarBit (v i.succ) • e.alpha^(l + i.succ.val)) =
          ∑ i : Fin d, scalarBit (u i.castSucc) • e.alpha^(1+l + i.castSucc.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i.castSucc i.succ rfl]
      change scalarBit (u i.castSucc) • e.alpha^(l + (i.val + 1)) =
        scalarBit (u i.castSucc) • e.alpha^(1+l + i.val)
      rw [show l + (i.val + 1) = 1+l + i.val by omega]
    rw [same, add_assoc, ← add_assoc (∑ i : Fin d, _), CharTwo.add_self_eq_zero, zero_add]
    simp only [Fin.val_zero, Fin.val_last, Nat.add_zero]
    rw [show 1+l + d = l + (d+1) by omega]

#print axioms Andreev.Direct.digit_spill

end Andreev.Direct
