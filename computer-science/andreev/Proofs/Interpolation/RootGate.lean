import RootSource
import GatePins

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {s d n m k : ℕ} {S : Fin (portWidth d) → Bool} {P : PortNetwork}
  {x : Fin s → Bool} {g : ℕ → Bool → Bool → Bool}

def firstPin (h : k < 2^d) : Fin (portWidth d) := ⟨4*k, by unfold portWidth; omega⟩
def secondPin (h : k < 2^d) : Fin (portWidth d) := ⟨4*k+1, by unfold portWidth; omega⟩

theorem RootEq.output (root : RootEq x g P S) (lo : s ≤ k) (hi : k < 2^d) :
    S (rootOutput hi) =
      g k (P.route d 0 S (firstPin hi)) (P.route d 0 S (secondPin hi)) := by
  rw [root]
  have low : ¬ (rootOutput hi).val / 4 < s := by simp only [rootOutput]; omega
  have two : (rootOutput hi).val % 4 = 2 := by simp only [rootOutput]; omega
  have which : (rootOutput hi).val / 4 = k := by simp only [rootOutput]; omega
  rw [rootSource, dif_neg low, if_neg (by omega), dif_pos two]
  congr 2 <;> first | exact which | apply Fin.ext; simp only [firstPin,secondPin,which]

theorem topOp_gate (C : RawCircuit n m) (s : ℕ) (u : Fin m) :
    topOp s C (s+u.val) = gateOp (gateTag (C.node u)) := by
  have ok : s ≤ s + u.val ∧ s + u.val - s < m := by omega
  rw [topOp, dif_pos ok]
  rw [show (⟨s + u.val - s, ok.2⟩ : Fin m) = u by ext; simp]

theorem topOp_out (C : RawCircuit n m) (hm : m ≤ s) :
    topOp s C (2*s) = fun a _ => a := by
  rw [topOp, dif_neg (by omega), if_pos rfl]

#print axioms RootEq.output
#print axioms topOp_gate
#print axioms topOp_out

end Andreev.Bit
