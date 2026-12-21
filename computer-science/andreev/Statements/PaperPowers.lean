import CubicFiber
import PowerTest

namespace Andreev.Paper

open Polynomial CubicFiber
open scoped Classical

/-- Lemma 7. Use the actual set of good parameters. The argument works
for any nonzero parameter in any finite field, hence in every extension. -/
theorem lemma7 {E : Type*} [Field E] [Fintype E] {a : E} (ha : a ≠ 0) :
    (∀ t, (Q a t).degree = 3) ∧
    2 * (Fintype.card E - 1) ≤
      3 * (Finset.univ.filter (fun t => Irreducible (Q a t))).card := by
  obtain ⟨S,hs,h⟩ := exists_irreducible_cubics ha
  have sub : S ⊆ Finset.univ.filter (fun t => Irreducible (Q a t)) :=
    fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h t ht⟩
  refine ⟨degree_Q a,?_⟩
  have := Finset.card_le_card sub
  omega

/-- Lemma 8. Count all and only the arguments with nonzero power values. -/
theorem lemma8 {K : Type*} [Field K] [Fintype K] (H : K[X]) {r c d : ℕ}
    (hr : 2 ≤ r) (hdiv : r ∣ Fintype.card K - 1) (hc : 0 < c) (hd : d = r * c)
    (hsmall : (d : ℝ) ≤ Real.sqrt (Fintype.card K) / 100) (hdeg : H.natDegree ≤ d)
    (hnot : ¬∃ G : K[X], H = G ^ r) :
    ((Finset.univ.filter (fun x => ∃ v : K, v ≠ 0 ∧ H.eval x = v ^ r)).card : ℝ) <
      (Fintype.card K : ℝ) / 2 + 2 * d * Real.sqrt (Fintype.card K) :=
  PowerTest.power_test H _ hr hdiv hc hd (by linarith) hdeg
    (fun _ hx => (Finset.mem_filter.mp hx).2) hnot

#print axioms lemma7
#print axioms lemma8

end Andreev.Paper
