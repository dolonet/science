import CostOr
import CostWidth
import CostPrograms

namespace Andreev.Cost

open DG285.ProgramCost

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  {S : Finset K} {n s k H : ℕ} {T : Table S s}

/-- Forget data tests on the unused suffix. This is only used to
preserve existence, not to infer uniqueness on a larger solution set. -/
def prefixTable (T : Table S s) (hn : n ≤ s) : Table S n where
  label := T.label
  switchAvailable := T.switchAvailable
  fixedAllowed := T.fixedAllowed
  dataAddress := ⟨fun i => T.dataAddress (Fin.castLE hn i),
    fun _ _ h => Fin.ext (congrArg (@Fin.val s) (T.dataAddress.injective h))⟩
  dataOutsideSwitch i := T.dataOutsideSwitch (Fin.castLE hn i)
  dataList i := T.dataList (Fin.castLE hn i)
  disjointData i := T.disjointData (Fin.castLE hn i)

theorem universal_or (hu : Universal T k) (hs : 2 ≤ s) :
    let n := (s+1)/2
    ∃ (hn : n ≤ s) (u : Program S), ∀ x : Input n, x ≠ (fun _ => false) →
      Accepts (prefixTable T hn) k u x := by
  let n := (s+1)/2
  have hn : n ≤ s := by dsimp [n]; omega
  obtain ⟨c, hc⟩ := or_circuit n (by dsimp [n]; omega)
  obtain ⟨u, hu'⟩ := hu c (by dsimp [n]; omega) hn
  refine ⟨hn,u,?_⟩
  intro x hx
  let y : Input s := fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else false
  have pre : (fun j => y (Fin.castLE hn j)) = x := by
    funext j
    simp [y, j.isLt]
  have ok : padded hn c.accepted y :=
    ⟨by rw [pre]; exact (hc x).mpr hx, fun j hj => by simp [y,Nat.not_lt.mpr hj]⟩
  obtain ⟨f, hf⟩ := (hu' y).mpr ok
  refine ⟨f,hf.1,fun j => ?_,hf.2.2⟩
  have test := hf.2.1 (Fin.castLE hn j)
  rw [show y (Fin.castLE hn j) = x j from congrFun pre j] at test
  exact test

theorem data_cost (hu : Universal T k) (hs : 2 ≤ s) (hH : 1 ≤ H)
    (small : ∀ i b, (T.dataList i b).card ≤ H) :
    (((s + 1) / 2 : ℕ) : ℝ) - 1 ≤ (k + 1 : ℝ) * Real.logb 2 ((2:ℝ) * H) := by
  obtain ⟨hn,u,ok⟩ := universal_or hu hs
  exact or_width (prefixTable T hn) u hH (fun i => small (Fin.castLE hn i)) ok

#print axioms universal_or
#print axioms data_cost

end Andreev.Cost
