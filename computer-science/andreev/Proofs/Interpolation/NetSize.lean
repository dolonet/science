import NetCases

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

def universalCost (g s : ℕ) :=
  total (programSize s (networkDepth s) + s) g ((netNumber s (networkDepth s)).size+1)

theorem universalCost_upper {s : ℕ} (hs : 2 ≤ s) (g : ℕ) :
    universalCost g s ≤ (211 + 98*g) * (s * (Nat.log 2 s + 1)) := by
  have pos : s ≤ s * (Nat.log 2 s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have size := program_bound hs
  have lanes := lane_bound hs
  have nodes : (netNumber s (networkDepth s)).size+1 ≤ 98 * (s * (Nat.log 2 s + 1)) := by
    change laneSize (networkDepth s) + (laneSize (networkDepth s) + (s+1)) + 1 ≤ _
    omega
  have cost := Nat.mul_le_mul_left g nodes
  rw [← Nat.mul_assoc, Nat.mul_comm g 98] at cost
  rw [Nat.add_mul]
  unfold universalCost total
  omega

theorem universalCost_lower (s g : ℕ) : s ≤ universalCost g s := by
  unfold universalCost total
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

abbrev CircuitSize := {s : ℕ // 2 ≤ s}

def sizeWord (s : CircuitSize) := marks s.val

def programCount (s : CircuitSize) := programSize s.val (networkDepth s.val)

structure ToProgram where
  size : CircuitSize
  n : ℕ
  m : ℕ
  c : RawCircuit n m
  fits : m ≤ size.val

def ToProgram.word (i : ToProgram) :=
  wordPair (sizeWord i.size) (circuitWord i.c)

noncomputable def ToProgram.bits (i : ToProgram) : Fin (programCount i.size) → Bool :=
  compileBits _ i.c i.fits

theorem ToProgram.time : WordTime ToProgram.word (fun i => List.ofFn i.bits) := by
  have sz : WordTime ToProgram.word (fun i => marks i.size.val) :=
    (WordTime.self ToProgram.word).left
  have circuit : WordTime ToProgram.word (fun i => circuitWord i.c) :=
    (WordTime.self ToProgram.word).right
  have layout := sz.layout (fun i => i.size.property)
  exact circuit.compileBitsTime sz layout.depth layout.blocks (fun i => i.fits)

#print axioms universalCost_upper
#print axioms universalCost_lower
#print axioms ToProgram.time

end Andreev.Bit
