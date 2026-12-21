import FamilyTime
import TraceInput

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

structure TraceSource (s : ℕ) where
  n : ℕ
  g : ℕ
  C : RawCircuit n g
  fit : g ≤ s

theorem TraceSource.length {s q : ℕ} (a : TraceSource s) (hs : 2 ≤ s) (sq : s ≤ q) :
    (circuitWord a.C).length ≤ 10 * q ^ 2 := by
  let c : ToProgram := ⟨⟨s,hs⟩,a.n,a.g,a.C,a.fit⟩
  have h := c.word_length
  rw [ToProgram.word, wordPair_length] at h
  exact (Nat.le_add_left _ _).trans
    (h.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left sq 2)))

theorem TraceInput.with_source (i : TraceInput) (a : TraceSource i.s) :
    (wordPair i.word (circuitWord a.C)).length ≤ 20 * (Q i.f)^2 := by
  rw [wordPair_length]
  have h := i.word_length
  have g := a.length i.hs i.size
  omega

#print axioms TraceSource.length
#print axioms TraceInput.with_source

end Andreev.Bit
