import FrameDigits
import FrameExists

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

noncomputable def rawWord (a : F) (n v : ℕ) : F :=
  ∑ i : Fin n, scalarBit (v.testBit i.val) • a ^ i.val

def FullWords (a : F) (m : ℕ) : Prop :=
  Function.Injective (fun i : Fin (2^m) => rawWord a m i.val)

theorem BitFrame.raw_eq (e : BitFrame F m) (n v : ℕ) :
    rawWord e.alpha n v = e.word n v := by
  simp only [rawWord, BitFrame.word, BitFrame.put, Nat.zero_add]

theorem BitFrame.fullWords (e : BitFrame F m) : FullWords e.alpha m := by
  simpa only [FullWords, e.raw_eq] using e.word_injective (n := m) le_rfl

theorem BitFrame.raw_coord (e : BitFrame F m) (v : ℕ) (j : Fin m) :
    e.coord (rawWord e.alpha m v) j = scalarBit (v.testBit j.val) := by
  rw [e.raw_eq, BitFrame.word]
  simpa only [Nat.zero_add] using e.put_at 0 (fun i : Fin m => scalarBit (v.testBit i.val))
    (by omega) j

#print axioms BitFrame.raw_eq
#print axioms BitFrame.fullWords
#print axioms BitFrame.raw_coord

end Andreev.Bit
