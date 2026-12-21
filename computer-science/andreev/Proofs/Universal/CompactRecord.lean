import CompactSlots

namespace Andreev.Bit.Compact

open DG29.TraceControls Andreev.Bit.BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ} (e : BitFrame F m)

/-- The first reading uses just the record at the start of the field word.
The two child records and all controls fit in the compact second reading. -/
noncomputable def unpackRecord (room : 22 * packSlots d + 5 ≤ m) (v : F) : SiteRecord d :=
  fun q t => scalarBit.symm (e.coord v ⟨((signalNumber d).rank (q, t)).val, by
    apply lt_of_lt_of_le ((signalNumber d).rank (q, t)).isLt
    rw [signal_width]
    omega⟩)

theorem unpack_record (room : 22 * packSlots d + 5 ≤ m) (r : SiteRecord d) :
    unpackRecord e room (e.recordField r) = r := by
  funext q t
  have fit : 0 + (signalNumber d).size ≤ m := by
    rw [signal_width]
    omega
  have read := e.put_at 0 (recordDigits r) fit ((signalNumber d).rank (q, t))
  simp only [Nat.zero_add] at read
  simp only [unpackRecord, recordField, read]
  simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

noncomputable def blockRecords (room : 22 * packSlots d + 5 ≤ m)
    (f : PackPoint s d → F) : Records d :=
  fun a => unpackRecord e room (f (blockPoint s d a))

theorem blockRecords_pack (room : 22 * packSlots d + 5 ≤ m) (x : Fin s → Bool)
    (z : Records d) : blockRecords e room (e.packArray x z) = z := by
  funext a
  exact unpack_record e room (z a)

def Canonical (room : 22 * packSlots d + 5 ≤ m) (f : PackPoint s d → F) : Prop :=
  (∀ j, f (.inl j) = 0 ∨ f (.inl j) = 1) ∧
  (∀ a, e.recordField (unpackRecord e room (f (blockPoint s d a))) = f (blockPoint s d a)) ∧
  ∀ j, f (.inr (.inr j)) = 0

theorem canonical_pack (room : 22 * packSlots d + 5 ≤ m) (x : Fin s → Bool)
    (z : Records d) : Canonical e room (e.packArray x z) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro j
    cases h : x j <;> simp [packArray, h]
  · intro a
    change e.recordField (unpackRecord e room (e.recordField (z a))) = e.recordField (z a)
    rw [unpack_record]

theorem canonical_iff (room : 22 * packSlots d + 5 ≤ m) (f : PackPoint s d → F) :
    Canonical e room f ↔ e.packArray (dataBits f) (blockRecords e room f) = f := by
  constructor
  · rintro ⟨data, records, padding⟩
    funext p
    rcases p with j | (a | j)
    · rcases data j with h | h <;> simp [packArray, dataBits, truthBit_iff, h]
    · exact records a
    · exact (padding j).symm
  · intro h
    rw [← h]
    exact canonical_pack e room (dataBits f) (blockRecords e room f)

#print axioms unpack_record
#print axioms blockRecords_pack
#print axioms canonical_iff
#print axioms canonical_pack

end Andreev.Bit.Compact
