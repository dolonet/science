import FixedRoom
import FixedBudget
import FixedLinear

namespace Andreev.Bit.WideInput

open DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem high_built {I : Type*} (s : I → WideInput)
    (hh : ∀ i, 2 ≤ (s i).a.f.natDegree)
    (bound : ∀ i, (48504000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      fixedMargin (s i).a.p (s i).a.f.natDegree (s i).cap)
    (high : ∀ i, Q (s i).a.f / 3 < (s i).cap) : Built s := by
  apply linear_built
  intro i m pos size _ _
  let a := (s i).a
  have hp := a.hp.out.two_le
  have height : 2 ≤ a.f.natDegree := hh i
  have order : 2 ≤ a.p ^ a.f.natDegree := hp.trans
    ((pow_one a.p).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have gapDenom : 0 < a.f.natDegree * a.p := Nat.mul_pos (by omega) (by omega)
  have size' : 1000 * m ≤ 12126000000 * (a.s + 1) *
      (Nat.log 2 (a.p ^ a.f.natDegree) + 1) := by
    change 1000 * m ≤ 12126000000 * (a.s + 1) *
      (Nat.log 2 (Fintype.card (AdjoinRoot a.f)) + 1) at size
    rwa [card_residue a.f a.monic] at size
  have budget := fixed_budget a.hs order (by
    simpa only [fixedMargin] using bound i) gapDenom
  exact fixed_linear hp height pos (high i) (size'.trans budget.1)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ size') _).trans budget.2)

#print axioms Andreev.Bit.WideInput.high_built

end Andreev.Bit.WideInput
