import BitFrame

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

private theorem coord_put (e : BitFrame F m) (l : ℕ) {n : ℕ}
    (a : Fin n → Bit) (hl : l + n ≤ m) (j : Fin m) :
    e.coord (e.put l a) j =
      ∑ i : Fin n, a i • (if j.val = l + i.val then (1 : Bit) else 0) := by
  rw [put, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Pi.smul_apply, e.power ⟨l + i.val, by omega⟩ j]
  simp only [Fin.ext_iff, Fin.val_mk]

theorem put_at (e : BitFrame F m) (l : ℕ) {n : ℕ}
    (a : Fin n → Bit) (hl : l + n ≤ m) (i : Fin n) :
    e.coord (e.put l a) ⟨l + i.val, by omega⟩ = a i := by
  rw [coord_put e l a hl, Finset.sum_eq_single i]
  · simp [smul_eq_mul]
  · intro k _ hki
    have h : l + i.val ≠ l + k.val := by
      intro h
      exact hki (Fin.ext (by omega))
    simp [h]
  · simp

theorem put_off (e : BitFrame F m) (l : ℕ) {n : ℕ}
    (a : Fin n → Bit) (hl : l + n ≤ m) (j : Fin m)
    (h : j.val < l ∨ l + n ≤ j.val) :
    e.coord (e.put l a) j = 0 := by
  rw [coord_put e l a hl]
  apply Finset.sum_eq_zero
  intro i _
  have hne : j.val ≠ l + i.val := by omega
  simp [hne]

theorem put_shift (e : BitFrame F m) (l t : ℕ) {n : ℕ} (a : Fin n → Bit) :
    e.alpha ^ t * e.put l a = e.put (t + l) a := by
  simp only [put, Finset.mul_sum, mul_smul_comm, ← pow_add, Nat.add_assoc]

theorem word_injective (e : BitFrame F m) {n : ℕ} (hn : n ≤ m) :
    Function.Injective (fun i : Fin (2 ^ n) => e.word n i.val) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hcoord := congrArg (fun z => e.coord z ⟨k, by omega⟩) h
    change e.coord (e.word n x.val) ⟨k, by omega⟩ =
      e.coord (e.word n y.val) ⟨k, by omega⟩ at hcoord
    have read (v : ℕ) :
        e.coord (e.word n v) ⟨k, by omega⟩ = scalarBit (v.testBit k) := by
      simpa only [word, Nat.zero_add] using
        (e.put_at 0 (fun i : Fin n => scalarBit (v.testBit i.val)) (by omega) ⟨k, hk⟩)
    rw [read, read] at hcoord
    exact scalarBit.injective hcoord
  · have bound (v : Fin (2 ^ n)) : v.val < 2 ^ k :=
      lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (bound x), Nat.testBit_lt_two_pow (bound y)]

end BitFrame

#print axioms Andreev.Bit.BitFrame.put_at
#print axioms Andreev.Bit.BitFrame.put_off
#print axioms Andreev.Bit.BitFrame.put_shift
#print axioms Andreev.Bit.BitFrame.word_injective

end Andreev.Bit
