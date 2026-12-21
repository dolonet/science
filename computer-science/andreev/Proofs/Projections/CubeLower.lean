import CubeZero
import CubeOperations

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

abbrev Bottom (I : Type) (k : ℕ) := {s : Finset I // s.card ≤ k}

noncomputable def lowerSum {k : ℕ} (a : Bottom I k → K) :=
  series (fun s => if h : s.card ≤ k then a ⟨s,h⟩ else 0)

theorem lower_degree {k : ℕ} (a : Bottom I k → K) : Deg I K k (lowerSum a) := by
  apply Deg.sum Finset.univ
  intro s _
  by_cases h : s.card ≤ k
  · exact ((piece_degree s).le h).scale _
  · simp only [dif_neg h, zero_mul]
    exact Deg.fixed _

theorem lower_injective {k : ℕ} : Function.Injective (lowerSum (I := I) (K := K) (k := k)) := by
  intro a b h
  let c (s : Finset I) := if h : s.card ≤ k then a ⟨s,h⟩ - b ⟨s,h⟩ else 0
  have large (s : Finset I) (hs : k < s.card) : c s = 0 := dif_neg (not_le_of_gt hs)
  have he (x : Finset I) (_ : x.card ≤ k) : series c x = 0 := by
    calc
      _ = lowerSum a x - lowerSum b x := by
        unfold series lowerSum
        rw [series, series, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s.card ≤ k <;> simp [c,hs,sub_mul]
      _ = _ := by rw [h,sub_self]
  have zero := series_unique large he
  funext s
  apply sub_eq_zero.mp
  simpa only [c, dif_pos s.property] using zero s.val

#print axioms lower_degree
#print axioms lower_injective

end Andreev.Modular
