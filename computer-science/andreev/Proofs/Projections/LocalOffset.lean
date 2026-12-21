import ReadOffsets

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] [CharP F 2]

private theorem bit_sum (a b : Bool) (x : F) :
    scalarBit a • x + scalarBit b • x = 0 ∨
      scalarBit a • x + scalarBit b • x = x := by
  cases a <;> cases b <;>
    simp [show scalarBit false = 0 by rfl, show scalarBit true = 1 by rfl]

private theorem low_digit_sum {m d : ℕ} (e : BitFrame F m) (a b : Bits d)
    (near : ∀ k : Fin d, k.val ≠ 0 → a k = b k) :
    digits e 0 a + digits e 0 b = 0 ∨ digits e 0 a + digits e 0 b = 1 := by
  cases d with
  | zero => simp [digits, BitFrame.put]
  | succ d =>
    simp only [digits, BitFrame.put, Fin.sum_univ_succ, Nat.zero_add, Fin.val_zero, pow_zero]
    have tail :
        (∑ k : Fin d, scalarBit (a k.succ) • e.alpha^k.succ.val) =
          ∑ k : Fin d, scalarBit (b k.succ) • e.alpha^k.succ.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [near k.succ (by simp)]
    rw [tail]
    have cancel (x y z : F) : x + z + (y + z) = x + y := by
      calc
        x + z + (y + z) = (x + y) + (z + z) := by ac_rfl
        _ = x + y := by simp
    rw [cancel]
    exact bit_sum (a 0) (b 0) (1 : F)

theorem local_offset {m d r : ℕ} (e : BitFrame F m) (s : Tags d r) (u v : Place d)
    (time : u.1 = v.1) (near : ∀ k : Fin d, k.val ≠ 0 → physical u k = physical v k)
    (diff : siteCode e s u ≠ siteCode e s v) :
    ∃ j : Fin 3, siteCode e s v = localOffset e d r j - siteCode e s u := by
  have split :
      siteCode e s u + siteCode e s v =
        (digits e 0 (physical u) + digits e 0 (physical v)) +
          (scalarBit u.2.2 • e.alpha^(d+r) + scalarBit v.2.2 • e.alpha^(d+r)) := by
    unfold siteCode placeCode
    rw [time]
    abel_nf
    simp [CharTwo.two_eq_zero]
  have nonzero : siteCode e s u + siteCode e s v ≠ 0 := by
    rw [← CharTwo.sub_eq_add, sub_ne_zero]
    exact diff
  suffices offsets : ∃ j : Fin 3, siteCode e s u + siteCode e s v = localOffset e d r j by
    obtain ⟨j, hj⟩ := offsets
    exact ⟨j, eq_sub_of_add_eq (by simpa only [add_comm] using hj)⟩
  rw [split] at nonzero ⊢
  rcases low_digit_sum e (physical u) (physical v) near with ha | ha <;>
    rcases bit_sum u.2.2 v.2.2 (e.alpha^(d+r)) with hb | hb <;>
    rw [ha, hb] at nonzero ⊢
  · exact (nonzero (by simp)).elim
  · exact ⟨1, by simp [localOffset]⟩
  · exact ⟨0, by simp [localOffset]⟩
  · exact ⟨2, by simp [localOffset, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]⟩

#print axioms Andreev.Direct.local_offset

end Andreev.Direct
