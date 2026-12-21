import OrbitPool
import Mathlib.Dynamics.PeriodicPts

namespace Andreev.Subfield

open Function

variable {K : Type} {r : ℕ}

theorem full_of_no_short (f : K → K) (z : K) (cycle : f^[r] z = z)
    (good : ∀ j : Fin (r / 2), f^[j.val + 1] z ≠ z) :
    Injective (fun i : Fin r => f^[i.val] z) := by
  have noCollision (i j : Fin r) (lt : i.val < j.val)
      (eq : f^[i.val] z = f^[j.val] z) : False := by
    let d := j.val - i.val
    have d_pos : 0 < d := by omega
    have d_lt : d < r := by omega
    have ret : f^[d] z = z := by
      have h := congrArg (f^[r - i.val]) eq
      rw [← iterate_add_apply, ← iterate_add_apply] at h
      rw [show r - i.val + i.val = r by omega,
        show r - i.val + j.val = d + r by omega, iterate_add_apply, cycle] at h
      exact h.symm
    by_cases small : d ≤ r / 2
    · exact good ⟨d - 1, by omega⟩ (by simpa only [Nat.sub_add_cancel d_pos] using ret)
    · have h : IsPeriodicPt f (r - d) z :=
        (show IsPeriodicPt f r z from cycle).sub ret
      have positive : 0 < r - d := by omega
      exact good ⟨r - d - 1, by omega⟩ (by simpa only [Nat.sub_add_cancel positive] using h)
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | same | gt
  · exact (noCollision i j lt eq).elim
  · exact same
  · exact (noCollision j i gt eq.symm).elim

theorem orbit_intersection (f : K → K) {z w : K}
    (cycleZ : f^[r] z = z) (cycleW : f^[r] w = w)
    (i j : Fin r) (eq : f^[i.val] z = f^[j.val] w) :
    ∃ k : Fin r, z = f^[k.val] w := by
  have h := congrArg (f^[r - i.val]) eq
  rw [← iterate_add_apply, ← iterate_add_apply,
    Nat.sub_add_cancel i.isLt.le, cycleZ] at h
  refine ⟨⟨(r - i.val + j.val) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, ?_⟩
  exact h.trans ((show IsPeriodicPt f r w from cycleW).iterate_mod_apply _).symm

#print axioms Andreev.Subfield.full_of_no_short
#print axioms Andreev.Subfield.orbit_intersection

end Andreev.Subfield
