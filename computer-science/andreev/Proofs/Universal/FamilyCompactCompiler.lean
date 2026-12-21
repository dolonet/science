import FamilyCompact
import TraceCompiler
import DirectBudget

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll

namespace Compact

theorem familyCount_eq (s : CircuitSize) :
    familyCount s = count s.val (networkDepth s.val) := tap_count _ _

theorem familyCount_lower (s : CircuitSize) :
    s.val * (Nat.log 2 s.val + 1) ≤ familyCount s := by
  have hw : s.val ≤ 2 ^ networkDepth s.val := by
    have := network_big s.val
    omega
  have hd : Nat.log 2 s.val + 1 ≤ 14 * networkDepth s.val + 5 := by
    unfold networkDepth
    omega
  rw [familyCount_eq]
  unfold count
  calc
    _ ≤ (2 ^ networkDepth s.val) * (14 * networkDepth s.val + 5) := Nat.mul_le_mul hw hd
    _ = (14 * networkDepth s.val + 5) * 2 ^ networkDepth s.val := Nat.mul_comm _ _
    _ ≤ _ := by omega

theorem familyCount_upper (s : CircuitSize) :
    familyCount s ≤ 209 * (s.val * (Nat.log 2 s.val + 1)) := by
  let L := Nat.log 2 s.val + 1
  have hs : 2 ≤ s.val := s.property
  have hw : 2 ^ networkDepth s.val ≤ 4 * s.val := network_small hs
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hprod : s.val ≤ s.val * L := Nat.le_mul_of_pos_right _ (by omega)
  rw [familyCount_eq]
  unfold count
  calc
    _ ≤ (14 * networkDepth s.val + 5) * (4 * s.val) + 4 * (s.val + 1) + 2 * s.val :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _) _
    _ = 56 * (s.val * L) + 82 * s.val + 4 := by dsimp [networkDepth, L]; ring
    _ ≤ 209 * (s.val * (Nat.log 2 s.val + 1)) := by change _ ≤ 209 * (s.val * L); omega

theorem familyCount_time : WordTime sizeWord (fun i => marks (familyCount i)) :=
  ((WordTime.self sizeWord).layout (fun i => i.property)).tapSize

theorem Family.gateCount (u : Family) : WordTime sizeWord (fun i => marks (u.gates i)) :=
  circuitWord_gateCount_time u.build

theorem Family.lower (u : Family) (s : CircuitSize) : s.val ≤ u.gates s :=
  (Nat.le_add_left _ _).trans (circuit_input_bound (u.circuit s) le_rfl)

end Compact

theorem ToProgram.compactTime : WordTime ToProgram.word (fun i => List.ofFn i.compactBits) := by
  have size : WordTime ToProgram.word (fun i => marks i.size.val) :=
    (WordTime.self ToProgram.word).left
  have circ : WordTime ToProgram.word (fun i => circuitWord i.c) :=
    (WordTime.self ToProgram.word).right
  exact ((size.layout (fun i => i.size.property)).compileTap
    (fun i => network_big i.size.val) circ (fun i => i.fits)).toBools

namespace Compact

theorem Family.realizes (u : Family) (i : ToProgram) (x : Fin i.size.val → Bool) :
    (u.circuit i.size).accepted (Fin.append i.compactBits x) ↔
      i.c.accepted (fun a => x (Fin.castLE i.inputs a)) ∧
        ∀ a : Fin i.size.val, i.n ≤ a.val → x a = false := by
  rw [u.agrees]
  have code : (fun j => i.compactBits ((familyNumber i.size).rank j)) =
      compile (networkDepth i.size.val) i.c i.fits (network_big i.size.val) := by
    funext j
    simp [ToProgram.compactBits, Numbering.rank]
  rw [code]
  exact compiler i.c i.fits i.inputs (network_big i.size.val) x

theorem Family.fixed {B : ℕ} (u : Family) (linear : Linear B) (s : CircuitSize)
    (p : Fin (familyCount s) → Bool) :
    ∃ g ≤ B * s.val, ∃ C : RawCircuit s.val g,
      ∀ x, C.accepted x ↔ (u.circuit s).accepted (Fin.append p x) := by
  let W := Tap s.val (networkDepth s.val)
  let bits : W → Bit := fun j => scalarBit (p ((familyNumber s).rank j))
  have small : 2 ^ networkDepth s.val ≤ 6 * s.val :=
    (network_small s.property).trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨g, hg, C, correct⟩ :=
    linear s.property (network_big s.val) small (LinearEquiv.refl Bit (W → Bit)) bits
  have decoded : bools ((LinearEquiv.refl Bit (W → Bit)) bits) =
      fun j => p ((familyNumber s).rank j) :=
    funext fun j => scalarBit.symm_apply_apply _
  refine ⟨g, hg, C, fun x => ?_⟩
  have hc : C.accepted x ↔ accepts (network_big s.val)
      (bools ((LinearEquiv.refl Bit (W → Bit)) bits)) x := correct x
  rw [decoded] at hc
  exact hc.trans (u.agrees s p x).symm

noncomputable def familyCode {n g : ℕ} (s : CircuitSize) (C : RawCircuit n g)
    (hg : g ≤ s.val) : Fin (familyCount s) → Bit :=
  fun i => scalarBit ((ToProgram.mk s n g C hg).compactBits i)

theorem Family.code_correct (u : Family) {n g : ℕ} (s : CircuitSize) (C : RawCircuit n g)
    (hg : g ≤ s.val) (hn : n ≤ s.val) (x : Fin s.val → Bool) :
    (u.circuit s).accepted (Fin.append (readPins (familyCode s C hg)) x) ↔
      C.accepted (fun j => x (Fin.castLE hn j)) ∧ ∀ j : Fin s.val, n ≤ j.val → x j = false := by
  let p := ToProgram.mk s n g C hg
  have pins : readPins (familyCode s C hg) = p.compactBits := by
    funext j
    exact scalarBit.symm_apply_apply (p.compactBits j)
  rw [pins]
  exact u.realizes p x

theorem familyCode_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → CircuitSize} {n g : I → ℕ} {C : ∀ i, RawCircuit (n i) (g i)}
    (num : Numbering Bit) (size : WordTime x (fun i => sizeWord (s i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ (s i).val) :
    MapTime x (fun i => Numbering.fin (familyCount (s i))) (fun _ => num)
      (fun i => familyCode (s i) (C i) (hg i)) := by
  let p i := ToProgram.mk (s i) (n i) (g i) (C i) (hg i)
  have words : WordTime x (fun i => List.ofFn (p i).compactBits) :=
    (size.pair circuit).trans (ToProgram.compactTime.reindex p)
  have count := SizeTime.fin (size.trans (familyCount_time.reindex s))
  refine (switchWord_time_iff num count).mp (words.congr (fun _ => rfl) ?_)
  intro i
  simp only [switchWord, Numbering.fin, Equiv.refl_apply, familyCode, Equiv.symm_apply_apply, p]

end Compact
end Andreev.Bit

#print axioms Andreev.Bit.Compact.familyCount_eq
#print axioms Andreev.Bit.Compact.familyCount_lower
#print axioms Andreev.Bit.Compact.familyCount_upper
#print axioms Andreev.Bit.Compact.familyCount_time
#print axioms Andreev.Bit.Compact.Family.gateCount
#print axioms Andreev.Bit.Compact.Family.lower
#print axioms Andreev.Bit.ToProgram.compactTime
#print axioms Andreev.Bit.Compact.Family.realizes
#print axioms Andreev.Bit.Compact.Family.fixed
#print axioms Andreev.Bit.Compact.Family.code_correct
#print axioms Andreev.Bit.Compact.familyCode_time
