import RootSource
import GateUses
import ChainTransfer

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

theorem RootEq.argument {n m s d : ℕ} {C : RawCircuit n m} {hm : m ≤ s}
    {x : Fin s → Bool} {S : Fin (portWidth d) → Bool}
    (root : RootEq x (topOp s C) (gateUses s (2^d) C hm).chain.network S)
    {i j : Fin (portWidth d)} (h : gateNeed s C i.val j.val) :
    (gateUses s (2^d) C hm).chain.network.route d 0 S j = S i := by
  apply PortUses.deliver (gateUses s (2^d) C hm) S _ h
  intro u v need
  change gateNeed s C u.val v.val at need
  have argument : s ≤ v.val / 4 ∧ v.val % 4 < 2 := by
    rcases need with
      ⟨a, _, address⟩ | ⟨a, _, _, address⟩ | ⟨a, _, _, address⟩ | ⟨_, address⟩ <;>
      rw [address] <;> omega
  simpa only [rootSource, dif_neg (Nat.not_lt.mpr argument.1), if_pos argument.2]
    using root v

theorem RootEq.data {s d : ℕ} {x : Fin s → Bool} {g : ℕ → Bool → Bool → Bool}
    {P : PortNetwork} {S : Fin (portWidth d) → Bool} (root : RootEq x g P S)
    (a : Fin s) (j : Fin (portWidth d)) (e : j.val = 4*a.val) : S j = x a := by
  have block : j.val / 4 = a.val := by omega
  have residue : j.val % 4 = 0 := by omega
  have bound : j.val / 4 < s := block.symm ▸ a.isLt
  have dataAddress : (⟨j.val / 4, bound⟩ : Fin s) = a := Fin.ext block
  simpa only [rootSource, dif_pos bound, if_pos residue, dataAddress] using root j

#print axioms RootEq.argument
#print axioms RootEq.data

end Andreev.Bit
