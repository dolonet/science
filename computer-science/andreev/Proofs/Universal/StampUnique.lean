import PackPoints
import FrameDigits

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

private theorem put_marker (e : BitFrame F m) (l : ℕ) (b : Bool) :
    e.put l (fun _ : Fin 1 => scalarBit b) = scalarBit b • e.alpha ^ l := by
  simp [put, Fin.sum_univ_one]

theorem stamp_injective (e : BitFrame F m) {d : ℕ} (hm : d + 9 ≤ m) :
    Function.Injective (fun a : PackSite d × Bool × Bool => e.stamp a.1 a.2.1 a.2.2) := by
  let digits (n v : ℕ) : Fin n → Bit := fun i => scalarBit (v.testBit i.val)
  let marker (b : Bool) : Fin 1 → Bit := fun _ => scalarBit b
  let fields (a : PackSite d) (u v : Bool) : F :=
    e.put 0 (digits d a.1.val) + e.put d (digits 6 a.2.val) +
      e.put (d + 6) (marker u) + e.put (d + 7) (marker v)
  have layout (a : PackSite d) (u v : Bool) :
      e.stamp a u v = e.alpha ^ (d + 8) + fields a u v := by
    simp only [stamp, word, fields, digits, marker, put_shift, Nat.add_zero, put_marker,
      add_assoc]
  have readLow (a : PackSite d) (u v : Bool) (i : Fin d) :
      e.coord (fields a u v) ⟨i.val, by omega⟩ = digits d a.1.val i := by
    simp only [fields, map_add, Pi.add_apply]
    rw [e.put_off d _ (by omega) _ (Or.inl i.isLt),
      e.put_off (d + 6) _ (by omega) _ (Or.inl (by simp only [Fin.val_mk]; omega)),
      e.put_off (d + 7) _ (by omega) _ (Or.inl (by simp only [Fin.val_mk]; omega))]
    simpa only [add_zero, Nat.zero_add] using e.put_at 0 (digits d a.1.val) (by omega) i
  have readResidue (a : PackSite d) (u v : Bool) (i : Fin 6) :
      e.coord (fields a u v) ⟨d + i.val, by omega⟩ = digits 6 a.2.val i := by
    simp only [fields, map_add, Pi.add_apply]
    rw [e.put_off 0 _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega)),
      e.put_off (d + 6) _ (by omega) _ (Or.inl (by simp only [Fin.val_mk]; omega)),
      e.put_off (d + 7) _ (by omega) _ (Or.inl (by simp only [Fin.val_mk]; omega))]
    simpa only [zero_add, add_zero] using e.put_at d (digits 6 a.2.val) (by omega) i
  have readFirst (a : PackSite d) (u v : Bool) :
      e.coord (fields a u v) ⟨d + 6, by omega⟩ = scalarBit u := by
    simp only [fields, map_add, Pi.add_apply]
    rw [e.put_off 0 _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega)),
      e.put_off d _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega)),
      e.put_off (d + 7) _ (by omega) _ (Or.inl (by simp only [Fin.val_mk]; omega))]
    simpa only [zero_add, add_zero, Fin.val_zero, marker] using
      e.put_at (d + 6) (marker u) (by omega) 0
  have readSecond (a : PackSite d) (u v : Bool) :
      e.coord (fields a u v) ⟨d + 7, by omega⟩ = scalarBit v := by
    simp only [fields, map_add, Pi.add_apply]
    rw [e.put_off 0 _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega)),
      e.put_off d _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega)),
      e.put_off (d + 6) _ (by omega) _ (Or.inr (by simp only [Fin.val_mk]; omega))]
    simpa only [zero_add, Fin.val_zero, add_zero, marker] using
      e.put_at (d + 7) (marker v) (by omega) 0
  rintro ⟨a, u, v⟩ ⟨b, u', v'⟩ h
  change e.stamp a u v = e.stamp b u' v' at h
  have hfields := add_left_cancel ((layout a u v).symm.trans (h.trans (layout b u' v')))
  have hu : u = u' := scalarBit.injective (by rw [← readFirst a u v, hfields, readFirst])
  have hv : v = v' := scalarBit.injective (by rw [← readSecond a u v, hfields, readSecond])
  have ha : a.1 = b.1 := by
    apply e.word_injective (by omega)
    change e.put 0 (digits d a.1.val) = e.put 0 (digits d b.1.val)
    congr 1
    funext i
    rw [← readLow a u v i, hfields, readLow]
  have hb : a.2 = b.2 := by
    apply e.word_injective (n := 6) (by omega)
    change e.put 0 (digits 6 a.2.val) = e.put 0 (digits 6 b.2.val)
    congr 1
    funext i
    rw [← readResidue a u v i, hfields, readResidue]
  exact Prod.ext (Prod.ext ha hb) (Prod.ext hu hv)

end BitFrame

#print axioms Andreev.Bit.BitFrame.stamp_injective

end Andreev.Bit
