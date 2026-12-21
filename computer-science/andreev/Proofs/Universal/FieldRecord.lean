import FrameDigits
import SiteTime
import ViewSupport

namespace Andreev.Bit

open DG29.TraceControls

theorem signal_width (d : ℕ) : (signalNumber d).size = 8 * packSlots d := by
  change packSlots d * 4 * 2 = 8 * packSlots d
  omega

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m d : ℕ}
variable (e : BitFrame F m)

noncomputable def recordDigits (r : SiteRecord d) (i : Fin (signalNumber d).size) : Bit :=
  scalarBit (r ((signalNumber d).elem i).1 ((signalNumber d).elem i).2)

noncomputable def recordField (r : SiteRecord d) : F :=
  e.put 0 (recordDigits r)

noncomputable def unpackRecord (room : 32 * packSlots d + 5 ≤ m) (v : F) : SiteRecord d :=
  fun q t => scalarBit.symm (e.coord v ⟨((signalNumber d).rank (q, t)).val, by
    apply lt_of_lt_of_le ((signalNumber d).rank (q, t)).isLt
    rw [signal_width]
    omega⟩)

theorem unpack_record (room : 32 * packSlots d + 5 ≤ m) (r : SiteRecord d) :
    e.unpackRecord room (e.recordField r) = r := by
  funext q t
  have fit : 0 + (signalNumber d).size ≤ m := by
    rw [signal_width]
    omega
  have read := e.put_at 0 (recordDigits r) fit ((signalNumber d).rank (q, t))
  simp only [Nat.zero_add] at read
  simp only [unpackRecord, recordField, read]
  simp only [recordDigits, Numbering.rank, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end BitFrame

theorem signal_rank_child (d : ℕ) (b : Bool) (q : PackIndex d) (t : Bool) :
    ((panelNumber d).rank (.inl (b, q, t))).val =
      (if b then 8 * packSlots d else 0) + ((signalNumber d).rank (q, t)).val := by
  rw [panelNumber_rank_child, Numbering.bool_rank_val]
  change b.toNat * (packSlots d * 8) + ((placeNumber d).rank q).val * 2 +
      (Numbering.bool.rank t).val =
    (if b then 8 * packSlots d else 0) +
      ((Numbering.bool.rank t).val + 2 * ((placeNumber d).rank q).val)
  cases b <;> simp [Bool.toNat] <;> omega

end Andreev.Bit

#print axioms Andreev.Bit.signal_width
#print axioms Andreev.Bit.BitFrame.unpack_record
#print axioms Andreev.Bit.signal_rank_child
