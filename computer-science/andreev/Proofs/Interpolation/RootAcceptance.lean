import SolvedRoot
import RootEval

namespace Andreev.Bit

open Andreev.Network

/-- The extra flips allow a fixed inversion on each data bit. Both uses
of that bit see the same value. -/
structure RootProgram (s : ℕ) where
  graph : PortNetwork
  op : ℕ → Bool → Bool → Bool
  flip : Fin s → Bool
  pad : Fin s → Bool

variable {s n m d : ℕ}

def RootProgram.read (u : RootProgram s) (x : Fin s → Bool) (a : Fin s) :=
  xor (x a) (u.flip a)

def RootProgram.accepts (u : RootProgram s) (big : 2*s < 2^d) (x : Fin s → Bool) : Prop :=
  (∃ S, RootEq (u.read x) u.op u.graph S ∧ S (rootOutput big) = true) ∧
  ∀ a, u.pad a = true → u.read x a = false

noncomputable def directProgram (d : ℕ) (C : RawCircuit n m) (hm : m ≤ s) : RootProgram s where
  graph := (gateUses s (2^d) C hm).chain.network
  op := topOp s C
  flip _ := false
  pad i := decide (n ≤ i.val)

theorem directProgram_correct (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (x : Fin s → Bool) :
    (directProgram d C hm).accepts big x ↔
      C.accepted (fun a => x (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → x a = false := by
  have data : (directProgram d C hm).read x = x := by
    funext a
    simp [RootProgram.read, directProgram]
  rw [RootProgram.accepts, data]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨S,h,out⟩
      exact (h.result big hn).symm.trans out
    · intro ok
      obtain ⟨S,h,_⟩ := root_unique d x (topOp s C) (gateUses s (2^d) C hm).chain.network
      exact ⟨S,h,(h.result big hn).trans ok⟩
  · simp only [directProgram, decide_eq_true_eq]

#print axioms RootProgram.accepts
#print axioms directProgram
#print axioms directProgram_correct

end Andreev.Bit
