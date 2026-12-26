import Grid.LanguageWriter
import Grid.LanguageComplement

/-! Theorems for fixed source languages, including the resource
bounds on the register frames and the size of the actual directory.
The graph and circuit use the two-pass output adapter. -/
namespace Grid.Languages
open Complexity.CookTableau BudgetRun
open TimeCircuit (clock)
variable {q a : ℕ} {L : Language}

open RowBridge Physical.Direct

theorem nl_hard (h : InNL L) :
    ∃ q a, ∃ M : LogGraph.Machine q a, ∃ K d A : ℕ, ∀ x : List Bool,
      (∃ out, RegLocal.graphBook M x = some out ∧ out.length ≤ K*(x.length+1)^d ∧
        Row out 1 1 2 (L x)) ∧
      (∀ R : LogGraph.Run.Scratch (LogGraph.Tape.wordBits M x.length),
        (LogGraph.Run.observeBounds M x).1 + R.payload.length +
          workspace (LogGraph.Tape.wordBits M x.length) ≤ A*(x.length+2).size) := by
  obtain ⟨q,a,M,hm⟩ := h
  obtain ⟨K,d,hk⟩ := graph_size M
  let k := 2*(q+M.factor+1+(a*M.factor+2))+9
  refine ⟨q,a,M,K,d,LogGraph.Tape.workspaceConstant M + 26*k+172,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨out,he,hr⟩ := Physical.Direct.graph M x
    rw [← RegLocal.graphBook_value] at he
    rw [propext (hm x)]
    exact ⟨_,he,hk x out he,hr⟩
  · intro R
    have hh : LogGraph.logWidth x.length = (x.length+2).size := by
      rw [← BudgetVerify.binaryWidth_eq, BudgetVerify.binaryWidth, if_neg (by omega)]
      rfl
    have H := graph_resident_with_adapter M x R
    dsimp only at H
    rw [hh] at H
    exact H

open TimeCircuit CircuitRun

theorem p_hard (h : InP L) (fixed : ℕ) :
    ∃ q a r, ∃ P : PolynomialDecider (q:=q) (a:=a) (r:=r) L,
    ∃ K d A : ℕ, ∀ x : List Bool,
      let w := capacity (alphabetSize q a) P.coefficient P.degree x.length
      storageBits w fixed + workspace w ≤ A*(x.length+1).size ∧
        ∃ y z, RegLocal.circuitBook P x true = some y ∧
          RegLocal.circuitBook P x false = some z ∧ y.length ≤ K*(x.length+1)^d ∧
          z.length ≤ K*(x.length+1)^d ∧ ∀ k,
            Row y (k+2) 1 3 (L x) ∧ Row z 1 (k+2) 3 (L x) := by
  obtain ⟨q,a,r,⟨P⟩⟩ := h
  obtain ⟨K,d,hk⟩ := circuit_size P
  obtain ⟨A,ha⟩ := circuit_words (alphabetSize q a) P.coefficient P.degree fixed
  refine ⟨q,a,r,P,K,d,A,fun x => ⟨ha x.length,?_⟩⟩
  obtain ⟨⟨y,hy,ry⟩,⟨z,hz,rz⟩⟩ := Physical.Direct.circuit P x 0
  rw [← RegLocal.circuitBook_value] at hy hz
  exact ⟨y,z,hy,hz,hk x true y hy,hk x false z hz,fun k =>
    ⟨widen ry (by omega) le_rfl le_rfl rfl,widen rz le_rfl (by omega) le_rfl rfl⟩⟩

end Grid.Languages
