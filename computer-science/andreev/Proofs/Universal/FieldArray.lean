import FieldRecord
import BlockRead

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}

noncomputable def dataBits (f : PackPoint s d → F) : Fin s → Bool :=
  fun i => truthBit (f (.inl i) = 1)

namespace BitFrame

variable (e : BitFrame F m)

noncomputable def packArray (x : Fin s → Bool) (z : Records d) : PackPoint s d → F
  | .inl j => if x j then 1 else 0
  | .inr (.inl a) => e.recordField (z a)
  | .inr (.inr _) => 0

noncomputable def blockRecords (room : 32 * packSlots d + 5 ≤ m)
    (f : PackPoint s d → F) : Records d :=
  fun a => e.unpackRecord room (f (blockPoint s d a))

theorem dataBits_pack (x : Fin s → Bool) (z : Records d) :
    dataBits (e.packArray x z) = x := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [dataBits, truthBit_iff]
  cases h : x j <;> simp [packArray, h]

theorem blockRecords_pack (room : 32 * packSlots d + 5 ≤ m) (x : Fin s → Bool)
    (z : Records d) : e.blockRecords room (e.packArray x z) = z := by
  funext a
  exact e.unpack_record room (z a)

theorem private_pack (big : 2*s < 2^d) (x : Fin s → Bool) (z : Records d) (a : PackSite d) :
    privateValue (e.packArray x z) a = if privateInput x a then 1 else 0 := by
  by_cases h : ∃ j : Fin s, rootSite d j.val = a
  · obtain ⟨j,rfl⟩ := h
    rw [privateInput_at big, privateValue, Finset.sum_eq_single j]
    · simp [packArray]
    · intro k _ hne
      apply if_neg
      intro hk
      have le : s ≤ 2^d := by omega
      have eq : Fin.castLE le k = Fin.castLE le j := rootSite_injective d hk
      exact hne (Fin.ext (congrArg (fun z : Fin (2^d) => z.val) eq))
    · simp
  · have off : ∀ i : Fin s, rootSite d i.val ≠ a := not_exists.mp h
    rw [privateInput_off x a off]
    simp [privateValue, off]

end BitFrame

#print axioms BitFrame.dataBits_pack
#print axioms BitFrame.blockRecords_pack
#print axioms BitFrame.private_pack

end Andreev.Bit
