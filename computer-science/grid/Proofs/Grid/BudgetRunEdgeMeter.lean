import Grid.BudgetRunEdgeCompose
import Grid.BudgetRunEdgeCost

/-! Charge the actual candidate list and the binary check used on every
candidate, with widths bounded before any candidate is generated. -/
namespace Grid.BudgetRun
open MatchCost Pipeline Binary Complexity.CookTableau ThreeMatching

def bitEdgesCharge (W K : ℕ) :=
  let A := maxSide K
  let U := W+A+7*K+3
  edgeMetadataCharge W K+
    (trialEdgeCharge U (3*K) K+3*(A*(10*A+4)+1)+5)*A^3+1+candidatesCharge A+1

theorem bitEdges_cost (cs : List WordClause) {W : ℕ}
    (hcs : ∀ c ∈ cs, c.1.1.length ≤ W ∧ c.2.1.1.length ≤ W ∧ c.2.2.1.length ≤ W) :
    (bitEdges cs).visits ≤ bitEdgesCharge W cs.length := by
  let S := prepareEdgeMetadata cs
  let E := S.value
  let K := cs.length
  let A := maxSide K
  let U := W+A+7*K+3
  let V := value E.side
  have ha : V ≤ A := by
    have H := (prepareEdgeMetadata_exact cs).2.2.2
    change V = width (sourceFormula cs) at H
    rw [H]
    simpa [maxSide] using width_bound (sourceFormula cs)
  have hk : E.clauseCount.length ≤ K := (prepareEdgeMetadata_lengths cs).2.1
  have hr : E.ringSize.length ≤ K+1 := (prepareEdgeMetadata_lengths cs).2.2.1
  have hp : E.ports.length ≤ 7*K+2 := (prepareEdgeMetadata_lengths cs).2.2.2.1
  have hn : E.varWords.length ≤ 3*K := (prepareEdgeMetadata_lengths cs).1
  have hroot : 1 ≤ U := by dsimp only [U]; omega
  have hw : W ≤ U := by dsimp only [U]; omega
  have hA : A ≤ U := by dsimp only [U]; omega
  have hU1 : K ≤ U := by dsimp only [U]; omega
  have hU2 : K+1 ≤ U := by dsimp only [U]; omega
  have hU3 : 7*K+2 ≤ U := by dsimp only [U]; omega
  have hv : ∀ w ∈ E.varWords, w.length ≤ U := by
    intro w hm
    exact (occurrenceWords_fit cs hcs w (compactWords_preserve _ hm)).trans hw
  have hm := Nat.mul_le_mul_right (44*U+25) hn
  have hPrice : trialEdgeCharge U E.varWords.length K ≤ trialEdgeCharge U (3*K) K := by
    unfold trialEdgeCharge sideCharge portCharge
    omega
  have counter (j : Fin V) : (signedCountTo j.val).visits ≤ A*(10*A+4)+1 := by
    have hj := j.isLt.le.trans ha
    exact (signedCountTo_cost j.val).trans (Nat.add_le_add_right (Nat.mul_le_mul hj (by omega)) 1)
  have htest (p : Triple V) :
      (visitTriple E cs p).2 ≤ trialEdgeCharge U (3*K) K+3*(A*(10*A+4)+1)+4 := by
    have hlen (i : Fin V) := (signedCountTo_length i.val).trans (i.isLt.le.trans (ha.trans hA))
    have ht := (bitTrial_cost E cs (signedCountTo p.1.val).value (signedCountTo p.2.1.val).value
      (signedCountTo p.2.2.val).value hroot (hlen p.1) (hlen p.2.1) (hlen p.2.2)
      (hr.trans hU2) (hp.trans hU3) (hk.trans hU1) hv
      (fun c hc => ⟨(hcs c hc).1.trans hw,(hcs c hc).2.1.trans hw,(hcs c hc).2.2.trans hw⟩)).trans hPrice
    have h₁ := counter p.1
    have h₂ := counter p.2.1
    have h₃ := counter p.2.2
    simp only [visitTriple]
    omega
  let D := trialEdgeCharge U (3*K) K+3*(A*(10*A+4)+1)+4
  have hc := filterScan_bound (visitTriple E cs) (candidates V) (K:=D) (fun p _ => htest p)
  rw [candidates_length] at hc
  have hd := hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (D+1) (Nat.pow_le_pow_left ha 3)) 1)
  have he : (candidatesScan V).visits ≤ candidatesCharge A :=
    (candidatesScan_cost V).trans (by unfold candidatesCharge Scan.eachCharge; gcongr)
  have hs : S.visits ≤ edgeMetadataCharge W K := prepareEdgeMetadata_cost cs hcs
  simp only [bitEdges,checkTriples,candidatesScan_value]
  change S.visits+(((filterScan (visitTriple E cs) (candidates V)).2)+(candidatesScan V).visits)+1 ≤
    edgeMetadataCharge W K+(D+1)*A^3+1+candidatesCharge A+1
  omega

end Grid.BudgetRun
