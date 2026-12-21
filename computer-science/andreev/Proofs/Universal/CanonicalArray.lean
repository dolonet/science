import FieldArray

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ} (e : BitFrame F m)

def Canonical (room : 32 * packSlots d + 5 ≤ m) (f : PackPoint s d → F) : Prop :=
  (∀ j, f (.inl j) = 0 ∨ f (.inl j) = 1) ∧
  (∀ a, e.recordField (e.unpackRecord room (f (blockPoint s d a))) = f (blockPoint s d a)) ∧
  ∀ j, f (.inr (.inr j)) = 0

theorem canonical_pack (room : 32 * packSlots d + 5 ≤ m) (x : Fin s → Bool)
    (z : Records d) : e.Canonical room (e.packArray x z) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro j
    cases h : x j <;> simp [packArray, h]
  · intro a
    change e.recordField (e.unpackRecord room (e.recordField (z a))) = e.recordField (z a)
    rw [e.unpack_record]

theorem canonical_iff (room : 32 * packSlots d + 5 ≤ m) (f : PackPoint s d → F) :
    e.Canonical room f ↔ e.packArray (dataBits f) (e.blockRecords room f) = f := by
  constructor
  · rintro ⟨data, records, padding⟩
    funext p
    rcases p with j | (a | j)
    · rcases data j with h | h <;> simp [packArray, dataBits, truthBit_iff, h]
    · exact records a
    · exact (padding j).symm
  · intro h
    rw [← h]
    exact e.canonical_pack room (dataBits f) (e.blockRecords room f)

end BitFrame

end Andreev.Bit

#print axioms Andreev.Bit.BitFrame.canonical_iff
#print axioms Andreev.Bit.BitFrame.canonical_pack
