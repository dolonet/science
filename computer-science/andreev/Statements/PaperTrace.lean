import CompleteTest
import SharpAll
import TraceKernel

namespace Andreev.Paper

open Polynomial Andreev.Trace

/-- Lemma 10. For each field this includes the equivalence, the degree
formula and an obstruction at every larger denominator degree. -/
theorem lemma10 {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]
    (hq : Fintype.card K = p ^ h) (hh : 2 ≤ h) :
    (∀ C N : K[X], 0 < C.natDegree → C.natDegree ≤ p ^ ((h - 1) / 2) →
      N.natDegree < p * C.natDegree →
      ((∀ x, C.eval x ≠ 0 → tr p h (N.eval x / C.eval x ^ p) = 0) ↔
        ∃! G : K[X], G.natDegree < C.natDegree ∧ N = G ^ p - C ^ (p - 1) * G)) ∧
    (∀ C N G : K[X], G.natDegree < C.natDegree → N = G ^ p - C ^ (p - 1) * G →
      N ≠ 0 → N.natDegree = (p - 1) * C.natDegree + G.natDegree) ∧
    ∀ c : ℕ, p ^ ((h - 1) / 2) < c → ∃ N : K[X], N.natDegree < p * c ∧
      Pass p h (X ^ c) N ∧ ∀ G, N ≠ delta p (X ^ c) G := by
  refine ⟨complete_test hq hh,?_,fun _ hc => Sharp.every_degree hq hh hc⟩
  intro C N G hg eq nz
  have hG : G ≠ 0 := by
    rintro rfl
    exact nz (by simpa [zero_pow (Fact.out (p := p.Prime)).ne_zero] using eq)
  rw [eq]
  exact delta_degree (p := p) C G hG hg

open DG29.TraceKernel

/-- Lemma 14. Polynomial.degree permits the zero polynomial even at
a strict bound of zero, including the empty set of sites. -/
theorem lemma14 {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m l : ℕ} (hK : Fintype.card K = 2 ^ (2 * m)) {T : Finset K}
    (hcard : T.card = 2 * l) (hsize : 2 * T.card ≤ 2 ^ m)
    {U : K[X]} (hU : U.degree < (3 * l : ℕ)) :
    (∀ v ∉ T, traceValue (2 * m) (U.eval v / (locator T).eval v ^ 2) = 0) ↔
      ∃! Z : K[X], Z.degree < (l : ℕ) ∧ U = Z ^ 2 + locator T * Z :=
  trace_kernel hK hcard hsize hU

#print axioms lemma10
#print axioms lemma14

end Andreev.Paper
