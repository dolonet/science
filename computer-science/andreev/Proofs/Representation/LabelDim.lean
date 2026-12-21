import Fractions

open scoped BigOperators
open FiniteDimensional

namespace Andreev.Trace

/-- The label space contains the constants and lies in the full row space. -/
theorem label_dim {I J T : Type} [Fintype T] [Nonempty T] (F : Type) [Field F]
    {u : ℕ} (hu : 0 < u) (l : T → I) (r : T → J) :
    0 < finrank F (labels F (Fin u → F) l r) ∧
      finrank F (labels F (Fin u → F) l r) ≤ u * Fintype.card T := by
  refine ⟨Submodule.one_le_finrank_iff.mpr ?_, ?_⟩
  · intro hbot
    have hone : (1 : T → Fin u → F) ∈ labels F (Fin u → F) l r :=
      Submodule.mem_sup_left ⟨1, rfl⟩
    rw [hbot] at hone
    obtain ⟨t⟩ := ‹Nonempty T›
    have hzero : (1 : T → Fin u → F) = 0 := by simpa using hone
    exact one_ne_zero (congrFun (congrFun hzero t) (⟨0, hu⟩ : Fin u))
  · calc
      finrank F (labels F (Fin u → F) l r) ≤ finrank F (T → Fin u → F) :=
        Submodule.finrank_le _
      _ = u * Fintype.card T := by
        rw [finrank_pi_fintype]
        simp [finrank_pi, Nat.mul_comm]

/-- The side's degree bound leaves room for the deleted denominators and
one cubic per orbit. -/
theorem enough_cubics {I T K : Type} [Field K] [Fintype K] [Fintype I] {x : T → K}
    (side : Andreev.CubicFiber.SideData (I := I) x) {n : ℕ}
    (hn : 3 * n ≤ Fintype.card K) :
    3 * (Fintype.card I + n) ≤ 2 * Fintype.card K - 2 := by
  have hd : 3 ≤ side.d := by
    have hc := side.c_pos
    rw [side.degree_eq]
    omega
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq' : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hsqrt_one : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr hq'
  have hsqrt : Real.sqrt (Fintype.card K) ≤ (Fintype.card K : ℝ) := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (Fintype.card K : ℝ) by positivity)
    have hprod := mul_nonneg (sub_nonneg.mpr hsqrt_one) (Real.sqrt_nonneg (Fintype.card K))
    nlinarith only [hs, hprod]
  have hdq : 100 * side.d ≤ Fintype.card K := by
    exact_mod_cast side.degree_small.trans hsqrt
  have hI := side.degree_le
  omega

#print axioms label_dim
#print axioms enough_cubics

end Andreev.Trace
