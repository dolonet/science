import Grid.CookBitTransmit

namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost

def compileWordCharge (q a r n T : ℕ) : ℕ :=
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  let S := addressScale q a v T B N W
  tableauCharge q a r n T +
    N*(N+W*(W+19)+11+(3*W+2)+3)+N*(3*W+2)*(triplePrice S+3)+3

theorem compileWordClauses_visits (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    (compileWordClauses P zero one input T).visits ≤
      compileWordCharge q a P.instructions.length input.length T := by
  let M := P.toMachine.padded
  let symbols := inputSymbols zero one input
  let n := symbols.length
  let B := band n T
  let v := P.instructions.length+a
  let W := maxWidth q a v B
  let C := tableau M symbols T
  let N := tableauBound q a v T B
  let S := addressScale q a v T B N W
  have hc : C.length ≤ N := tableau_length M symbols T
  have hcw : ∀ j, (getClause C j).length ≤ W := fun j =>
    tableau_width M symbols T _ (List.get_mem _ _ j.isLt)
  have ht := scanWordClauses_visits C W hcw
  have hb : (scanWordClauses C W).visits ≤
      N*(N+W*(W+19)+11+(3*W+2)+3)+N*(3*W+2)*(triplePrice S+3)+3 := by
    refine ht.trans ?_
    dsimp only [S,addressScale,triplePrice,wordPrice]
    gcongr
  have hs := (Scan.visits_le_total (scanTableau P zero one input T)).trans
    (scanTableau_total P zero one input T)
  unfold compileWordClauses compileWordCharge
  dsimp only
  rw [scanTableau_value]
  simpa only [C,N,S,n,symbols,v,B,W,inputSymbols,List.length_map,Nat.add_assoc] using
    Nat.add_le_add hs hb

def compileInputCharge (q a r n T : ℕ) : ℕ :=
  let B := band n T
  let W := maxWidth q a (r+a) B
  let N := tableauBound q a (r+a) T B
  let V := baseVariables q a (r+a) T B+N*(W+1)
  compileWordCharge q a r n T + (N*(3*W+2)*(27*(V+1)+52)+2)

private theorem size_polynomial (n : ℕ) : n.size ≤ n+1 :=
  Nat.size_le.mpr ((Nat.lt_succ_self n).trans_le
    ((Nat.le_succ (n+1)).trans (Estimates.twoPow (n+1))))

theorem compileMatchingInput_visits (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) :
    (compileMatchingInput P zero one input T).visits ≤
      compileInputCharge q a P.instructions.length input.length T := by
  have hraw := compileWordClauses_correct P zero one input T
  dsimp only at hraw
  have hc := compileWordClauses_visits P zero one input T
  have hb := emit_bounds P zero one input T
  dsimp only at hb
  have hw := (Nat.size_le_size hb.2).trans (size_polynomial _)
  have ht := (scanTransmit_visits (emit P zero one input T)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hb.1
      (Nat.add_le_add_right (Nat.mul_le_mul_left 27 hw) 52)) 2)
  unfold compileMatchingInput compileInputCharge
  dsimp only
  rw [hraw.1,wordTransmit_eq _ _ hraw.2]
  exact Nat.add_le_add hc ht

end Grid.Pipeline.Binary
