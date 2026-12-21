import ProgramSlot
import LaneCodes
import GateChain
import GateOpTime

namespace Andreev.Bit

open Andreev.Network

variable {s d n m : ℕ}

def RootProgram.digit (u : RootProgram s) : ProgramSlot s d → Bool
  | .inl (a,b) => codeDigit (u.graph.retAt a) b
  | .inr (.inl (a,b)) => codeDigit (u.graph.sendAt a) b
  | .inr (.inr (.inl (r,a,b))) => u.op r.val a b
  | .inr (.inr (.inr a)) => u.pad a

def RootProgram.pack (u : RootProgram s) (d : ℕ) : Setting s d :=
  fun i => u.digit ((programNumber s d).elem i)

theorem RootProgram.pack_slot (u : RootProgram s) (a : ProgramSlot s d) :
    u.pack d (slot s d a) = u.digit a := by
  simp only [pack, slot, Numbering.rank, Equiv.apply_symm_apply]

theorem RootProgram.pack_ret (u : RootProgram s) (a : Lane d) :
    getRet (u.pack d) a = u.graph.retAt a := by
  simp only [getRet, pack_slot, digit, code_roundtrip]

theorem RootProgram.pack_send (u : RootProgram s) (a : Lane d) :
    getSend (u.pack d) a = u.graph.sendAt a := by
  simp only [getSend, pack_slot, digit, code_roundtrip]

noncomputable def compileBits (d : ℕ) (C : RawCircuit n m) (hm : m ≤ s) : Setting s d :=
  (directProgram d C hm).pack d

#print axioms RootProgram.digit
#print axioms RootProgram.pack_slot
#print axioms RootProgram.pack_ret
#print axioms RootProgram.pack_send
#print axioms compileBits

end Andreev.Bit
