import Grid.ClosedDirectoryCells

/-! The header and explicit one-dimensional cell directory printed by
both ordinary machines agree with the BookTape wire format. -/
namespace Grid.Closed.Graph
open Register Code Macro CircuitTape ScanDigits

def directoryTouched : List Slot := 52::55::56::cellTouched

theorem header_bits_changes (input : Grid.Closed.Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (hn : 0 < v 11) (hf : v 23 < 2) :
    ∃ z, Fits z w ∧ z 23 = 0 ∧
      (∀ j, j ∉ directoryTouched → z j = v j) ∧
      Changes (Print.headerBits printer 51 50 11 52 53 23 93 94) input w v
        (BookTape.headers (v 51) (v 50) 1 (v 11) (width (v 11)) ++ pointBits (v 11) (RowBridge.points (v 11))) z := by
  let k := (v 11).size
  let a := Function.update v 56 (2^k-1)
  let b := Function.update a 52 k
  let c := Function.update b 55 0
  have hk : k ≤ w := Nat.size_le.mpr (hv 11)
  have hk1 : 0 < k := Nat.size_pos.mpr hn
  have hwf : k < 2^w := hk.trans_lt (Estimates.twoPow w)
  have hMask : 2^k-1 < 2^w := (by have := Nat.two_pow_pos k; omega : 2^k-1 < 2^k).trans_le
    (Nat.pow_le_pow_right (by decide) hk)
  have ha := updates_fit hv 56 _ hMask
  have hb := updates_fit ha 52 _ hwf
  have hc := updates_fit hb 55 0 (Nat.two_pow_pos w)
  have hAE := marked_width_changes input w v hv (i:=11) (j:=56) (by decide) hn
  have hBE := count_marks_changes input w a ha (i:=56) (j:=52) (by decide) k hwf hk (by simp [a])
  have hCE := Print.header_changes input w b hb printer (B:=51) (terms:=50) (n:=11) (width:=52)
    (by decide) (by decide) (by decide) (by decide)
  have hWidth : k = width (c 11) := by
    have H : c 11 = v 11 := by simp [a,b,c]
    simp [width,H,Nat.succ_le_of_lt hk1]
  obtain ⟨z,hz,hz23,hzK,hzE⟩ := cells_changes input w c hc hw k hk hWidth (by simp [a,b,c])
    (by simpa [a,b,c] using hf)
  refine ⟨z,hz,hz23,?_,?_⟩
  · intro j hj
    have hh : j ≠ 52 ∧ j ≠ 55 ∧ j ≠ 56 ∧ j ∉ cellTouched := by
      simpa only [directoryTouched,List.mem_cons,not_or] using hj
    exact (hzK j hh.2.2.2).trans (by simp [a,b,c,hh.1,hh.2.1,hh.2.2.1])
  · have H : k = width (v 11) := by simpa [a,b,c] using hWidth
    have he := hAE.seq (hBE.seq (hCE.seq hzE))
    simpa only [List.nil_append,show b 51 = v 51 by simp [a,b],show b 50 = v 50 by simp [a,b],
      show b 11 = v 11 by simp [a,b],show b 52 = k by simp [b],
      show c 11 = v 11 by simp [a,b,c],H] using he

end Grid.Closed.Graph
