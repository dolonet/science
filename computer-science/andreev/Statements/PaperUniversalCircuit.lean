import CompactConstruction
import CubicOrder

namespace Andreev.Paper

open Andreev.Bit Andreev.Network Andreev.Unroll

/-- Acceptance by the source circuit with uniquely zero-padded input. -/
def acceptsPadded (i : ToProgram) (x : Fin i.size.val → Bool) : Prop :=
  i.c.accepted (fun a => x (Fin.castLE i.inputs a)) ∧
    ∀ a : Fin i.size.val, i.n ≤ a.val → x a = false

/-- The selected prefix of one common circuit realizes the source circuit. -/
def realizesCompact (v : Compact.Family) : Prop :=
  ∀ (i : ToProgram) x,
    (v.circuit i.size).accepted (Fin.append i.compactBits x) ↔ acceptsPadded i x

/-- Every setting of the common circuit admits a circuit of linear size. -/
def fixedCompact (v : Compact.Family) (B : ℕ) : Prop :=
  ∀ (s : CircuitSize) (σ : Fin (Compact.familyCount s) → Bool),
    ∃ g ≤ B * s.val, ∃ d : RawCircuit s.val g,
      ∀ x, d.accepted x ↔ (v.circuit s).accepted (Fin.append σ x)

/-- Lemma 16. The same compact program order is used by the compiler and
the circuit. Both machines have running time polynomial in the size budget. -/
theorem lemma16 :
    ∃ (v : Compact.Family) (B : ℕ),
      OrderTime (fun s => s.val) sizeWord (fun s => circuitWord (v.circuit s)) ∧
      OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.compactBits) ∧
      (∀ s : CircuitSize,
        Compact.familyCount s = Compact.count s.val (networkDepth s.val) ∧
        s.val * (Nat.log 2 s.val + 1) ≤ Compact.familyCount s ∧
        Compact.familyCount s ≤ 209 * (s.val * (Nat.log 2 s.val + 1)) ∧
        v.gates s ≤ v.factor * (s.val * (Nat.log 2 s.val + 1))) ∧
      realizesCompact v ∧ fixedCompact v B := by
  obtain ⟨v⟩ := Compact.family
  obtain ⟨B,hB⟩ := Compact.linear
  refine ⟨v, B, v.build.orderPower 1 1 (fun s => by simp [sizeWord, marks_length]),
    ToProgram.compactTime.orderTime 10 ToProgram.word_length, ?_, v.realizes, v.fixed hB⟩
  intro s
  exact ⟨Compact.familyCount_eq s, Compact.familyCount_lower s, Compact.familyCount_upper s, v.size s⟩

#print axioms lemma16

end Andreev.Paper
