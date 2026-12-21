import CityFrame

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

theorem place_marker {F : Type} [Field F] [Algebra Bit F] {m d r : ℕ}
    (e : BitFrame F m) (room : d + r + 1 + 3 < m)
    (i j : ℕ) (hij : i < j) (hj : j ≤ 3) (v w : Bits d) (s t : Bits r) (a b : Bool) :
    e.alpha ^ i * placeCode e v s a ≠ e.alpha ^ j * placeCode e w t b := by
  let p : Fin m := ⟨d + r + 1 + j, by omega⟩
  have hp : p.val = d + r + 1 + j := rfl
  have read (k : ℕ) (hk : k ≤ j) (x : Bits d) (y : Bits r) (c : Bool) :
      e.coord (e.alpha ^ k * placeCode e x y c) p = if k = j then 1 else 0 := by
    have pos : e.coord (e.put k (fun l : Fin d => scalarBit (x l))) p = 0 :=
      e.put_off _ _ (by omega) p (Or.inr (by omega))
    have tag : e.coord (e.put (k + d) (fun l : Fin r => scalarBit (y l))) p = 0 :=
      e.put_off _ _ (by omega) p (Or.inr (by omega))
    have role : e.coord (e.alpha ^ (k + (d + r))) p = 0 := by
      rw [e.power ⟨k + (d + r), by omega⟩ p]
      simp only [Fin.ext_iff, Fin.val_mk, hp]
      exact if_neg (by omega)
    have marker : e.coord (e.alpha ^ (k + (d + r + 1))) p = if k = j then 1 else 0 := by
      have key : p.val = k + (d + r + 1) ↔ k = j := by omega
      rw [e.power ⟨k + (d + r + 1), by omega⟩ p]
      simp only [Fin.ext_iff, Fin.val_mk, key]
    simp only [placeCode, digits, mul_add, mul_smul_comm, ← pow_add,
      BitFrame.put_shift, Nat.add_zero, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [pos, tag, role, marker]
    simp
  intro eq
  have h := congrArg (fun q : F => e.coord q p) eq
  simp only [read i hij.le, read j le_rfl, ne_of_lt hij, if_false, if_true, zero_ne_one] at h

#print axioms Andreev.Direct.place_marker

end Andreev.Direct
