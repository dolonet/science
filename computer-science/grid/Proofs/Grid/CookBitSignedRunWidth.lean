import Grid.CookBitSignedRunRecords

/-! Bounds on the actual words produced by the tableau compiler. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.ThreeSAT

def clauseWordsFit (U : ℕ) (c : WordClause) : Prop :=
  c.1.1.length ≤ U ∧ c.2.1.1.length ≤ U ∧ c.2.2.1.length ≤ U

theorem clauseWordsFit_mono {U V : ℕ} (h : U ≤ V) {c : WordClause}
    (hc : clauseWordsFit U c) : clauseWordsFit V c :=
  ⟨hc.1.trans h,hc.2.1.trans h,hc.2.2.trans h⟩

theorem scanWords_fit {q a r T B : ℕ} (C : WideCNF (Variables q a r T B)) (W : ℕ)
    (c : WordClause) (hc : c ∈ (scanWordClauses C W).value) :
    clauseWordsFit (64*addressScale q a r T B C.length W) c := by
  simp only [scanWordClauses,Scan.bind_value] at hc
  obtain ⟨x,_,hx⟩ := List.mem_bind.mp hc
  simp only [scanTriple,List.mem_singleton] at hx
  subst c
  exact ⟨(WordExpr.encode_length _).trans (addressExpr_shape C W x.1.1).2,
    (WordExpr.encode_length _).trans (addressExpr_shape C W x.2.1.1).2,
    (WordExpr.encode_length _).trans (addressExpr_shape C W x.2.2.1).2⟩

def clauseWordCap (q a r n T : ℕ) : ℕ :=
  let v := r+a
  let B := band n T
  let W := maxWidth q a v B
  let N := tableauBound q a v T B
  64*addressScale q a v T B N W

theorem compileWords_fit (P : ListedMachine q a) (zero one : Fin a) (input : List Bool)
    (T : ℕ) (c : WordClause) (hc : c ∈ (compileWordClauses P zero one input T).value.clauses) :
    clauseWordsFit (clauseWordCap q a P.instructions.length input.length T) c := by
  let _C := tableau P.toMachine.padded (inputSymbols zero one input) T
  let B := band input.length T
  let v := P.instructions.length+a
  let _W := maxWidth q a v B
  let _N := tableauBound q a v T B
  unfold compileWordClauses at hc
  dsimp only at hc
  rw [scanTableau_value] at hc
  have hc' : c ∈ (scanWordClauses _C _W).value := by simpa only [_C,_W,B,v,inputSymbols,List.length_map] using hc
  have hn : _C.length ≤ _N := by
    simpa only [_C,_N,B,v,inputSymbols,List.length_map] using
      tableau_length P.toMachine.padded (inputSymbols zero one input) T
  refine clauseWordsFit_mono ?_ (scanWords_fit _C _W c hc')
  simp only [clauseWordCap,inputSymbols,List.length_map]
  change 64*addressScale q a v T B _C.length _W ≤ 64*addressScale q a v T B _N _W
  unfold addressScale
  omega

end Grid.Pipeline.Binary
