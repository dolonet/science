import Grid.RegLocalGraphArith
import Grid.RegLocalBook

/-! Simultaneous accounting at a local call. These results charge the
caller frame with the actual seek or ripple operands, in addition to
the adapter that consumes emitted bits. -/
namespace Grid.RegLocal
open Grid.CircuitRun

theorem seek_live {w : ℕ} (a : Word w) (bits : List Bool) :
    ∃ r : Observation w, seekFrom a.value ⟨word w 0,a⟩ bits = some r ∧
      r.position.value ≤ bits.length ∧
      rewind r.position.value r.position = some (word w 0) ∧
      (serializeWords ([a,r.position] : List (Word w))).length = 2*w := by
  obtain ⟨r,h,_,hp,hr⟩ := seek_moves a bits
  refine ⟨r,?_,hp,?_,?_⟩
  · simpa only [word_eq] using h
  · simpa only [word_eq] using hr
  · rw [serializeWords_length]
    rfl

theorem division_payload {w : ℕ} (f : DivisionFrame w) :
    f.payload.length = 4*w := by
  rw [DivisionFrame.payload,serializeWords_length]
  rfl

theorem graph_division_during_ripple {states alphabet : ℕ}
    (M : Grid.LogGraph.Machine states alphabet) (n : ℕ)
    (R : Grid.LogGraph.Run.Resident M n)
    (f : DivisionFrame (Grid.LogGraph.Tape.wordBits M n)) (u : RippleState)
    (h : RippleReached (rippleStart f.residue f.divisor.complement true) u) :
    let w := Grid.LogGraph.Tape.wordBits M n
    R.payload.length + f.payload.length +
      u.left.length + u.right.length + u.written.length+1 + Grid.RowBridge.workspace w ≤
        44*w+176 := by
  have H := (ripple_live f.residue f.divisor.complement true u h).2.2.1
  dsimp only
  rw [Grid.LogGraph.Run.Resident.payload_length,division_payload]
  unfold Grid.RowBridge.workspace Grid.RowBridge.adapterWidth
  omega

theorem graph_seek_during_ripple {states alphabet : ℕ}
    (M : Grid.LogGraph.Machine states alphabet) (n : ℕ)
    (R : Grid.LogGraph.Run.Resident M n)
    (f : LoopState (Grid.LogGraph.Tape.wordBits M n)) (u : RippleState)
    (h : RippleReached (rippleStart f.next (word _ 1) false) u) :
    let w := Grid.LogGraph.Tape.wordBits M n
    R.payload.length + (serializeWords f.words).length +
      u.left.length + u.right.length + u.written.length+1 + Grid.RowBridge.workspace w ≤
        43*w+176 := by
  have H := (ripple_live f.next (word _ 1) false u h).2.2.1
  have hf : (serializeWords f.words).length = 3*Grid.LogGraph.Tape.wordBits M n := by
    rw [serializeWords_length]
    rfl
  dsimp only
  rw [Grid.LogGraph.Run.Resident.payload_length,hf]
  unfold Grid.RowBridge.workspace Grid.RowBridge.adapterWidth
  omega

theorem circuit_sections_during_ripple {w : ℕ} (a : Layout w) (f : LoopState w)
    (regs : List (Word w)) (hregs : regs.length ≤ 4) (u : RippleState)
    (h : RippleReached (rippleStart (word w 2) a.sectionSize false) u) :
    (serializeWords (a.words ++ f.words ++ regs)).length +
      u.left.length+u.right.length+u.written.length+1 + Grid.RowBridge.workspace w ≤ 42*w+173 := by
  have H := (ripple_live (word w 2) a.sectionSize false u h).2.2.1
  rw [serializeWords_length,List.length_append,List.length_append]
  have h₁ : a.words.length = 7 := rfl
  have h₂ : f.words.length = 3 := rfl
  rw [h₁,h₂]
  have hx : (7+3+regs.length)*w ≤ 14*w := Nat.mul_le_mul_right _ (by omega)
  unfold Grid.RowBridge.workspace Grid.RowBridge.adapterWidth
  omega

end Grid.RegLocal
