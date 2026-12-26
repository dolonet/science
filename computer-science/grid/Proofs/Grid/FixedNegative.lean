import Grid.FixedCookBound
import Grid.FixedMatchingResult
import Grid.FixedSignedExact
import Grid.RecognizeHard

/-! A finite reduction on raw bit inputs. One output serves all five
targets and every indicated sign cap, with a single polynomial bound. -/
namespace Grid.FixedSigned
open Languages RectReader Recognize FiniteProgram Complexity.CookTableau
variable {q a : ℕ} {L : Language}

def fileOf (S : Source q a L) (x : List Bool) :=
  print (emit S.machine S.zero S.one x (S.time x)).variableCount
    (FixedCook.clauses S.machine S.zero S.one x (S.time x))

theorem fileOf_code (S : Source q a L) : Realized (fileOf S) :=
  print_code (FixedCook.source_bound S) (FixedCook.source_code S)

theorem negative (h : InCoNP L) :
    ∃ p : Code (List Bool) (List Bool), p.safe ∧ ∃ K d : ℕ, ∀ x : List Bool,
      let r := p.exec x
      r.1.length+r.2 ≤ K*(x.length+1)^d ∧
      Reduction (widthAtMost 3) r.1 (L x) ∧
      ∀ i j, Reduction (signsAtMost (i+2) (j+2)) r.1 (L x) := by
  obtain ⟨q,a,S,_,_,hr⟩ := negative_reduction h
  obtain ⟨p,hp,K,d,hk⟩ := FixedMatching.bit_program (fileOf_code S)
  refine ⟨p,hp,K,d,fun x => ⟨(hk x).2,?_⟩⟩
  obtain ⟨out,he,_,h₃,hs⟩ := hr x
  have hh : fileOf S x = out := Option.some.inj ((send_exact S x).symm.trans he)
  rw [(hk x).1,hh]
  exact ⟨h₃,hs⟩

end Grid.FixedSigned
