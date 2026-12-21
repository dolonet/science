import BooleanChecks
import SumProduct

namespace Andreev.VNP

open DG285.HCVerifier
open scoped BigOperators Classical

variable {X I V R : Type} [Field R] {u : X → I → Bool} {s : ℕ} {p : X → Prop}

theorem HasSum.select (h : Checks u s p) {a b : MvPolynomial V R}
    (ha : Atom a) (hb : Atom b) :
    HasSum u (2 * s + 8) (fun x => if p x then a else b) := by
  obtain ⟨f, bound, eval⟩ := h
  letI : DecidableEq Unit := Classical.decEq _
  let test : Formula (I ⊕ Unit) := renameBits Sum.inl f
  let bit : Formula (I ⊕ Unit) := .ref (.inr ())
  refine ⟨Unit, inferInstance, .or (.and test bit) (.and (.neg test) (.neg bit)),
    fun _ z => if z then a else b, ?_, ?_, ?_⟩
  · simp [test, bit, Formula.gates]
    omega
  · intro _ z
    cases z
    · exact hb
    · exact ha
  · intro x
    simp only [test, bit, Formula.eval, eval_rename, Sum.elim_inr, Fintype.prod_unique]
    change (∑ z : Unit → Bool, if f.eval (u x) && z () || !f.eval (u x) && !(z ()) then
      (if z () then a else b) else 0) = _
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm]
    by_cases hx : p x
    · simp [Equiv.funUnique, Fintype.univ_bool, hx, (eval x).2 hx]
    · have hfalse : f.eval (u x) = false := Bool.eq_false_of_not_eq_true (hx ∘ (eval x).1)
      simp [Equiv.funUnique, Fintype.univ_bool, hx, hfalse]

#print axioms Andreev.VNP.HasSum.select

end Andreev.VNP
