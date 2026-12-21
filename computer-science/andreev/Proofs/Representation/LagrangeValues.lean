import Storage

namespace Andreev.Trace

open Finset

noncomputable def monicValue {K T : Type} [Field K] [Fintype T]
    (x v : T → K) (a : K) : K := by
  classical
  exact (∏ t, (a - x t)) + ∑ t, (v t / (∏ u in univ.erase t, (x t - x u))) *
    (∏ u in univ.erase t, (a - x u))

#print axioms monicValue

end Andreev.Trace
