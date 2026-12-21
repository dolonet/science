import ReadSpec
import TransitionCode

namespace Andreev.Bit

def ReadSpec.addr (s : ReadSpec) (i : Fin s.n) : Fin s.q := s.e.symm (s.w.address i)

def ReadSpec.tags (s : ReadSpec) (j : Fin (s.n * s.q)) : Bool :=
  let ij := finProdFinEquiv.symm j
  label s.w ij.1 (s.e ij.2)

abbrev ReadAlphabet := (Unit ⊕ Unit ⊕ Unit) ⊕ (Unit ⊕ Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)

/-- Unary sizes and zero index, the two arithmetic tables, addresses and
the true-list incidence matrix. No instruction stream is included. -/
def ReadSpec.params (s : ReadSpec) : List ReadAlphabet :=
  wordPair (wordPair (marks s.q) (wordPair (marks s.k) (marks s.n)))
    (wordPair
      (wordPair (marks (s.e.symm 0).val)
        (wordPair (numericTable (opValues s.e (· + ·))) (numericTable (opValues s.e (· * ·)))))
      (wordPair (numericTable s.addr) (List.ofFn s.tags)))

theorem ReadSpec.params_length (s : ReadSpec) :
    s.params.length = s.q + (s.k + s.n) +
      ((s.e.symm 0).val + (s.q*s.q*s.q + s.q*s.q*s.q) + (s.n*s.q + s.n*s.q)) := by
  simp only [ReadSpec.params, wordPair_length, marks_length, numericTable_length, List.length_ofFn]

#print axioms ReadSpec.params
#print axioms ReadSpec.params_length

end Andreev.Bit
