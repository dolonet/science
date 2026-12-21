import ModularNode
import Mathlib.FieldTheory.Finite.Basic

namespace Andreev.Modular

variable {p n : ℕ} [Fact p.Prime]

theorem residue_test (a : ZMod p) (x : Fin n → Bool) :
    (Op.residue a).eval x = true ↔
      (((Finset.univ.filter (fun i => x i = true)).card : ℕ) : ZMod p) = a := by
  simp only [Op.eval, decide_eq_true_eq, flag, Finset.sum_boole]

theorem fits_residue {t : ℕ} {I : Type} [DecidableEq I] [Fintype I]
    (ht : 0 < t) (a : ZMod p) (b : Fin n → Finset I → Bool) :
    Fits t (Op.residue a) b := by
  refine ⟨∅, fun v => 1 - ((∑ i, v i) - a) ^ (p - 1), by simp, ?_, ?_⟩
  · intro x _
    have hp : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    by_cases h : (∑ i, flag p (b i x)) = a
    · simp only [Op.eval, decide_eq_true h, h, sub_self, zero_pow hp, sub_zero]
      rfl
    · have hpow := ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h)
      simp only [Op.eval, decide_eq_false h, hpow, sub_self]
      rfl
  · intro d v hv
    have hs := Deg.sum Finset.univ v (fun i _ => hv i)
    have hpow := (hs.sub (Deg.fixed a)).pow (p - 1)
    apply ((Deg.fixed 1).sub hpow).le
    simpa [factor, Nat.mul_assoc] using
      (Nat.le_mul_of_pos_left ((p - 1) * d) ht)

#print axioms Andreev.Modular.residue_test
#print axioms Andreev.Modular.fits_residue

end Andreev.Modular
