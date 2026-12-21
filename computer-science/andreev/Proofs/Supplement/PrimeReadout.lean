import PrimeOps
import UniformReadout

namespace Andreev.Bit

open Andreev.Network

structure PrimeRead where
  p : ℕ
  [hp : Fact p.Prime]
  k : ℕ
  n : ℕ
  accepts : (Fin n → Bool) → Prop
  w : ReadableTable (ZMod p) k accepts
  lt : k < p

attribute [instance] PrimeRead.hp

instance (s : PrimeRead) : NeZero s.p := ⟨s.hp.out.ne_zero⟩

def PrimeRead.spec (s : PrimeRead) : ReadSpec :=
  ⟨ZMod s.p, s.p, s.k, s.n, s.accepts, primeIndex s.p, s.w, s.lt⟩

abbrev PrimeInstance := (s : PrimeRead) × s.spec.Fits

def primeInput (t : PrimeInstance) :=
  let s := t.1.spec
  wordPair (wordPair (marks s.q) (wordPair (marks s.k) (marks s.n)))
    (wordPair (wordPair (numericTable s.addr) (List.ofFn s.tags)) (s.coefficients t.2))

/-- The arithmetic tables and the index of zero can be dropped from
the input in the natural numbering of a prime field. -/
theorem primeReadout :
    WordTime primeInput (fun t => t.1.spec.answers t.2) := by
  let embed (t : PrimeInstance) : ReadInstance := ⟨t.1.spec,t.2⟩
  have data := WordTime.self primeInput
  unfold primeInput at data
  have width : WordTime primeInput (fun t => marks t.1.p) := data.left.left
  have zero := WordTime.fixed primeInput (marks 0)
  have ops := width.residueOps
  have input := (data.left.pair ((zero.pair ops).pair data.right.left)).pair data.right.right
  refine WordTime.trans (y := fun t => readInput (embed t)) ?_ (uniformReadout.reindex embed)
  refine input.congr (fun _ => rfl) ?_
  intro t
  dsimp only [readInput, ReadSpec.params, embed, PrimeRead.spec]
  rw [primeIndex_zero]

#print axioms PrimeRead.spec
#print axioms primeInput
#print axioms primeReadout

end Andreev.Bit
