import Grid.RecognizeRow
import Grid.LanguageReductions

/-! Lower reductions on languages over arbitrary strings. The same
one-dimensional output meets each of the five target predicates
precisely on the source language. Width limits are on occurrences. -/
namespace Grid.Recognize
open Languages RectReader RowBridge TimeCircuit CircuitRun
variable {L : Language}

theorem graph_reduction (h : InNL L) :
    ∃ q a, ∃ M : LogGraph.Machine q a, ∃ K d A : ℕ, ∀ x : List Bool,
      (∀ R : LogGraph.Run.Scratch (LogGraph.Tape.wordBits M x.length),
        (LogGraph.Run.observeBounds M x).1 + R.payload.length +
          workspace (LogGraph.Tape.wordBits M x.length) ≤ A*(x.length+2).size) ∧
      ∃ out, RegLocal.graphBook M x = some out ∧ out.length ≤ K*(x.length+1)^d ∧
        Reduction (signsAtMost 1 1) out (L x) ∧ Reduction (widthAtMost 2) out (L x) := by
  obtain ⟨q,a,M,K,d,A,hk⟩ := nl_hard h
  refine ⟨q,a,M,K,d,A,fun x => ?_⟩
  obtain ⟨⟨out,he,hl,hr⟩,hs⟩ := hk x
  exact ⟨hs,out,he,hl,sign_row hr,pair_row hr⟩

theorem circuit_reduction (h : InP L) (fixed : ℕ) :
    ∃ q a r, ∃ P : PolynomialDecider (q:=q) (a:=a) (r:=r) L,
    ∃ K d A : ℕ, ∀ x : List Bool,
      let w := capacity (alphabetSize q a) P.coefficient P.degree x.length
      storageBits w fixed + workspace w ≤ A*(x.length+1).size ∧
        ∃ y z, RegLocal.circuitBook P x true = some y ∧
          RegLocal.circuitBook P x false = some z ∧ y.length ≤ K*(x.length+1)^d ∧
          z.length ≤ K*(x.length+1)^d ∧ OnRow (widthAtMost 3) y ∧ OnRow (widthAtMost 3) z ∧
          ∀ k, Reduction (signsAtMost (k+2) 1) y (L x) ∧
            Reduction (signsAtMost 1 (k+2)) z (L x) := by
  obtain ⟨q,a,r,P,K,d,A,hk⟩ := p_hard h fixed
  refine ⟨q,a,r,P,K,d,A,fun x => ?_⟩
  obtain ⟨hs,y,z,hy,hz,ly,lz,hm⟩ := hk x
  exact ⟨hs,y,z,hy,hz,ly,lz,
    row_format (hm 0).1 (fun _ _ _ _ hw => decide_eq_true hw),
    row_format (hm 0).2 (fun _ _ _ _ hw => decide_eq_true hw),
    fun k => ⟨sign_row (hm k).1,sign_row (hm k).2⟩⟩

theorem negative_reduction (h : InCoNP L) :
    ∃ q a, ∃ S : Languages.Source q a (fun x => ¬L x), ∃ K d : ℕ, ∀ x : List Bool,
      ∃ out, send S x = some out ∧ visits S x out ≤ K*(x.length+1)^d ∧
        Reduction (widthAtMost 3) out (L x) ∧
        ∀ i j, Reduction (signsAtMost (i+2) (j+2)) out (L x) := by
  obtain ⟨q,a,S,K,d,hk⟩ := conp_hard h
  refine ⟨q,a,S,K,d,fun x => ?_⟩
  obtain ⟨out,he,ht,hr⟩ := hk x
  exact ⟨out,he,ht,triple_row (hr 0 0),fun i j => sign_row (hr i j)⟩

end Grid.Recognize
