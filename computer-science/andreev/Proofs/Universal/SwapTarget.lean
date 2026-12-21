import SwapRoot
import SwapWrite

namespace Andreev.Bit.Compact

open Andreev.Network Andreev.Unroll

noncomputable def compile (d : ℕ) {n m s : ℕ} (C : RawCircuit n m) (hm : m ≤ s)
    (big : 2*s < 2^d) : Program s d :=
  write big (gateUses s (2^d) C hm).chain.compileSwaps (topOp s C)
    (fun i => decide (n ≤ i.val)) (fun _ => false)

#print axioms compile

end Andreev.Bit.Compact
