import FamilyTime
import JointInput
import TraceBits

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll

noncomputable def traceCode {n g : ℕ} (s : CircuitSize) (C : RawCircuit n g)
    (hg : g ≤ s.val) : Fin (programCount s) → Bit :=
  fun i => scalarBit ((ToProgram.mk s n g C hg).bits i)

theorem traceCode_correct (u : UniversalFamily) {n g : ℕ} (s : CircuitSize) (C : RawCircuit n g)
    (hg : g ≤ s.val) (hn : n ≤ s.val) (x : Fin s.val → Bool) :
    (u.circuit s).accepted (Fin.append (readPins (traceCode s C hg)) x) ↔
      C.accepted (fun j => x (Fin.castLE hn j)) ∧ ∀ j : Fin s.val, n ≤ j.val → x j = false := by
  let p := ToProgram.mk s n g C hg
  have pins : readPins (traceCode s C hg) = p.bits := by
    funext j
    exact scalarBit.symm_apply_apply (p.bits j)
  rw [pins]
  exact u.realizes p x

theorem traceCode_time {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {s : I → CircuitSize} {n g : I → ℕ} {C : ∀ i, RawCircuit (n i) (g i)}
    (num : Numbering Bit) (size : WordTime x (fun i => sizeWord (s i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ (s i).val) :
    MapTime x (fun i => Numbering.fin (programCount (s i))) (fun _ => num)
      (fun i => traceCode (s i) (C i) (hg i)) := by
  let p i := ToProgram.mk (s i) (n i) (g i) (C i) (hg i)
  have words : WordTime x (fun i => List.ofFn (p i).bits) :=
    (size.pair circuit).trans (ToProgram.time.reindex p)
  have count := SizeTime.fin (size.trans (programCount_time.reindex s))
  refine (switchWord_time_iff num count).mp (words.congr (fun _ => rfl) ?_)
  intro i
  simp only [switchWord, Numbering.fin, Equiv.refl_apply, traceCode, Equiv.symm_apply_apply, p]

end Andreev.Bit

#print axioms Andreev.Bit.traceCode_correct
#print axioms Andreev.Bit.traceCode_time
