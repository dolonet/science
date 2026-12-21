import HighCases
import HighLarge

namespace Andreev.Bit.WideInput

open DG285.Membership.FieldInput

theorem high_graph {I : Type*} (s : I → WideInput)
    (bound : ∀ i, (194016000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      highMargin (Q (s i).a.f) (s i).cap) : Built s :=
  high_cases s bound (Andreev.Network.high_large (fun i : {j // 5 ≤ (s j).a.p} => s i.val)
    (fun i => i.property) (fun i => bound i.val))

#print axioms high_graph

end Andreev.Bit.WideInput
