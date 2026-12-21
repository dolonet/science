import PackPoints
import FrameDigits

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

theorem stamp_ne (e : BitFrame F m) {d : ℕ} (hm : d + 12 ≤ m)
    (i j : ℕ) (lt : i < j) (hi : j ≤ 3) (a b : PackSite d) (u v w z : Bool) :
    e.alpha ^ i * e.stamp a u v ≠ e.alpha ^ j * e.stamp b w z := by
  let p : Fin m := ⟨d + 8 + j, by omega⟩
  have hp : p.val = d + 8 + j := rfl
  have read (k : ℕ) (hk : k ≤ j) (c : PackSite d) (x y : Bool) :
      e.coord (e.alpha ^ k * e.stamp c x y) p = if k = j then 1 else 0 := by
    have low : e.coord (e.put k
        (fun l : Fin d => scalarBit (c.1.val.testBit l.val))) p = 0 :=
      e.put_off _ _ (by omega) p (Or.inr (by omega))
    have residue : e.coord (e.put (k + d)
        (fun l : Fin 6 => scalarBit (c.2.val.testBit l.val))) p = 0 :=
      e.put_off _ _ (by omega) p (Or.inr (by omega))
    have marker (t : ℕ) (ht : t < 8) :
        e.coord (e.alpha ^ (k + (d + t))) p = 0 := by
      rw [e.power ⟨k + (d + t), by omega⟩ p]
      simp only [Fin.ext_iff, Fin.val_mk, hp]
      exact if_neg (by omega)
    have tag : e.coord (e.alpha ^ (k + (d + 8))) p = if k = j then 1 else 0 := by
      have key : p.val = k + (d + 8) ↔ k = j := by omega
      rw [e.power ⟨k + (d + 8), by omega⟩ p]
      simp only [Fin.ext_iff, Fin.val_mk, key]
    simp only [stamp, word, mul_add, mul_smul_comm, ← mul_assoc, ← pow_add,
      put_shift, Nat.add_zero, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [low, residue, marker 6 (by omega), marker 7 (by omega), tag]
    simp
  intro eq
  have h := congrArg (fun q : F => e.coord q p) eq
  simp only [read i lt.le, read j le_rfl, ne_of_lt lt, if_false, if_true, zero_ne_one] at h

end BitFrame

#print axioms Andreev.Bit.BitFrame.stamp_ne

end Andreev.Bit
