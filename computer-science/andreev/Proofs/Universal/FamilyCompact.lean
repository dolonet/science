import CompactRange
import UniversalCircuit

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

namespace Compact

def familyNumber (s : CircuitSize) : Numbering (Tap s.val (networkDepth s.val)) :=
  tapNumber s.val (networkDepth s.val)

def familyCount (s : CircuitSize) : ℕ := (familyNumber s).size

/-- A common bounded-size circuit receiving the compact switch bits as a
prefix in their tap numbering. -/
structure Family where
  factor : ℕ
  gates : CircuitSize → ℕ
  circuit : ∀ s, RawCircuit (familyCount s + s.val) (gates s)
  size : ∀ s, gates s ≤ factor * (s.val * (Nat.log 2 s.val + 1))
  build : WordTime sizeWord (fun s => circuitWord (circuit s))
  agrees : ∀ s (p : Fin (familyCount s) → Bool) (x : Fin s.val → Bool),
    (circuit s).accepted (Fin.append p x) ↔
      accepts (network_big s.val) (fun j => p ((familyNumber s).rank j)) x

end Compact

noncomputable def ToProgram.compactBits (i : ToProgram) : Fin (Compact.familyCount i.size) → Bool :=
  fun j => Compact.compile (networkDepth i.size.val) i.c i.fits (network_big i.size.val)
    ((Compact.familyNumber i.size).elem j)

end Andreev.Bit

#print axioms Andreev.Bit.Compact.Family
#print axioms Andreev.Bit.ToProgram.compactBits
