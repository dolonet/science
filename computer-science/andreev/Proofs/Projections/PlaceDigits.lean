import CityFrame

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

theorem place_digits {F : Type} [Field F] [Algebra Bit F] {m d r : ℕ}
    (e : BitFrame F m) (room : d+r+1 < m) {v w : Bits d} {s t : Bits r}
    {a b : Bool} (eq : placeCode e v s a = placeCode e w t b) :
    v = w ∧ s = t ∧ a = b := by
  simp only [placeCode, digits, add_assoc, add_right_inj] at eq
  have coord (j : Fin m) (u : Bits d) (z : Bits r) (c : Bool) :
      e.coord (e.put 0 (fun i => scalarBit (u i)) +
        e.put d (fun i => scalarBit (z i)) + scalarBit c • e.alpha^(d+r)) j =
      e.coord (e.put 0 (fun i => scalarBit (u i))) j +
        e.coord (e.put d (fun i => scalarBit (z i))) j +
        (if j.val = d+r then scalarBit c else 0) := by
    simp only [map_add, Pi.add_apply, map_smul, Pi.smul_apply,
      e.power ⟨d+r, by omega⟩ j, Fin.ext_iff, Fin.val_mk]
    split <;> simp [smul_eq_mul]
  have read (j : Fin m) :=
    (coord j v s a).symm.trans
      ((congrArg (fun x => e.coord x j) (by simpa only [← add_assoc] using eq)).trans
        (coord j w t b))
  refine ⟨funext (fun i => ?_), funext (fun i => ?_), ?_⟩
  · have h := read ⟨0 + i.val, by have := i.isLt; omega⟩
    rw [e.put_at 0 _ (by omega) i, e.put_at 0 _ (by omega) i,
      e.put_off d _ (by omega) _ (Or.inl (by simp [i.isLt])),
      e.put_off d _ (by omega) _ (Or.inl (by simp [i.isLt]))] at h
    have hi : 0 + i.val ≠ d+r := by have := i.isLt; omega
    exact scalarBit.injective (by simpa only [Fin.val_mk, if_neg hi, add_zero] using h)
  · have h := read ⟨d + i.val, by have := i.isLt; omega⟩
    rw [e.put_at d _ (by omega) i, e.put_at d _ (by omega) i,
      e.put_off 0 _ (by omega) _ (Or.inr (by simp)),
      e.put_off 0 _ (by omega) _ (Or.inr (by simp))] at h
    have hi : d + i.val ≠ d+r := by have := i.isLt; omega
    exact scalarBit.injective (by simpa only [Fin.val_mk, if_neg hi, add_zero, zero_add] using h)
  · have h := read ⟨d+r, by omega⟩
    rw [e.put_off 0 _ (by omega) _ (Or.inr (by simp)),
      e.put_off 0 _ (by omega) _ (Or.inr (by simp)),
      e.put_off d _ (by omega) _ (Or.inr (by simp)),
      e.put_off d _ (by omega) _ (Or.inr (by simp))] at h
    exact scalarBit.injective (by simpa only [Fin.val_mk, if_pos rfl, zero_add] using h)

#print axioms Andreev.Direct.place_digits

end Andreev.Direct
