import NinePath
import NineBuild

namespace Andreev.Trace.Nine

open Polynomial Andreev.CubicFiber

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]

def sites (c : K) (t : Bool) : K := if t then -(c^2) else c+1

theorem at_sites (hq : Fintype.card K = 3^9) {c : K}
    (hc : (minpoly (ZMod 3) c).natDegree = 9) :
    Function.Injective (sites c) ∧ Nonempty (Jump.Core 3 9 15 (sites c) Space) := by
  obtain ⟨_,xy,_,first,second,reg⟩ := path hc
  have hx := reg (c+1) (Or.inl rfl)
  have hy := reg (-(c^2)) (Or.inr rfl)
  have sep : phi 1 (-(c^2)) ≠ phi 1 (c+1) := by
    intro e
    have root := (eval_Q_eq_zero_iff hy.1 hy.2.1).mpr e
    rcases (eval_Q_eq_zero_iff_orbit one_ne_zero hx.1 hx.2.1 hx.2.2.2.2.2.1).mp root with
      h | h | h
    · exact xy h.symm
    · exact first h
    · exact second h
  have inject : Function.Injective (fun t => phi 1 (sites c t)) := by
    intro s t e
    cases s <;> cases t
    · rfl
    · exact (sep e.symm).elim
    · exact (sep e).elim
    · rfl
  refine ⟨fun _ _ e => inject (congrArg (phi 1) e),two_rows hq (sites c) ?_ ?_ inject⟩
  · intro t
    cases t
    · exact hx.1
    · exact hy.1
  · intro t
    cases t
    · exact hx.2.1
    · exact hy.2.1

#print axioms Andreev.Trace.Nine.at_sites

end Andreev.Trace.Nine
