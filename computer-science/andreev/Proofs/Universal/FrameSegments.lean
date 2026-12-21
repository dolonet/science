import FrameDigits

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m n : ℕ} (e : BitFrame F m)

noncomputable def segments (u v : Fin n → Bit) (b : Bool) : F :=
  e.put 0 u + e.alpha ^ n * e.put 0 v + e.alpha ^ (2 * n) * (if b then 1 else 0)

private theorem coord_segments (h : 2 * n + 1 ≤ m) (u v : Fin n → Bit) (b : Bool)
    (j : Fin m) :
    e.coord (e.segments u v b) j =
      e.coord (e.put 0 u) j + e.coord (e.put n v) j +
        (if j.val = 2 * n then scalarBit b else 0) := by
  rw [segments, e.put_shift]
  simp only [Nat.add_zero, map_add, Pi.add_apply]
  cases b
  · simp [scalarBit]
  · have hp := e.power ⟨2 * n, by omega⟩ j
    simpa [scalarBit, Fin.ext_iff] using
      congrArg (fun x => e.coord (e.put 0 u) j + e.coord (e.put n v) j + x) hp

theorem segments_low (h : 2 * n + 1 ≤ m) (u v : Fin n → Bit) (b : Bool)
    (i : Fin n) : e.coord (e.segments u v b) ⟨i.val, by omega⟩ = u i := by
  have hu : e.coord (e.put 0 u) ⟨i.val, by omega⟩ = u i := by
    simpa only [Nat.zero_add] using e.put_at 0 u (by omega) i
  rw [e.coord_segments h, hu, e.put_off n v (by omega) _ (Or.inl i.isLt)]
  simp [show i.val ≠ 2 * n by omega]

theorem segments_mid (h : 2 * n + 1 ≤ m) (u v : Fin n → Bit) (b : Bool)
    (i : Fin n) : e.coord (e.segments u v b) ⟨n + i.val, by omega⟩ = v i := by
  rw [e.coord_segments h, e.put_off 0 u (by omega) _ (Or.inr (by change 0 + n ≤ n + i.val; omega)),
    e.put_at n v (by omega) i]
  simp [show n + i.val ≠ 2 * n by omega]

theorem segments_last (h : 2 * n + 1 ≤ m) (u v : Fin n → Bit) (b : Bool) :
    e.coord (e.segments u v b) ⟨2 * n, by omega⟩ = scalarBit b := by
  rw [e.coord_segments h, e.put_off 0 u (by omega) _ (Or.inr (by change 0 + n ≤ 2 * n; omega)),
    e.put_off n v (by omega) _ (Or.inr (by change n + n ≤ 2 * n; omega))]
  simp

theorem segments_high (h : 2 * n + 1 ≤ m) (u v : Fin n → Bit) (b : Bool)
    (j : Fin m) (hj : 2 * n < j.val) : e.coord (e.segments u v b) j = 0 := by
  rw [e.coord_segments h, e.put_off 0 u (by omega) _ (Or.inr (by omega)),
    e.put_off n v (by omega) _ (Or.inr (by omega))]
  simp [show j.val ≠ 2 * n by omega]

end BitFrame

#print axioms Andreev.Bit.BitFrame.segments_low
#print axioms Andreev.Bit.BitFrame.segments_mid
#print axioms Andreev.Bit.BitFrame.segments_last
#print axioms Andreev.Bit.BitFrame.segments_high

end Andreev.Bit
