import Grid.GreedyRunPhysical

/-! Running the controller's writer from the captured optimizer buffer
to actual ordinary DNF output. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Complexity Complexity.Stream ScanDigits Control
open Capture (Memory tracks arity otherArity raw output indexWord tempWord scratch)
open Stacks (Trace)

def writerClock (m r n : ℕ) :=
  m*(4*m+6)+1 + 1 + (9*m+3*r+17) + 1 + (n*FrameCode.frameCap m+1)

def printed (m n : ℕ) (bits : List Bool) :=
  rowHeader m (outputWidth m) ++ streamFrames m n bits

theorem writer_extract (m n : ℕ) (bits : List Bool) (H : bits.length = n*frameSize (m+2)) :
    extract m bits = some (printed m n bits) := by
  have HN : 0 < frameSize (m+2) := by simp [frameSize]
  have HM : bits.length % frameSize (m+2) = 0 := by rw [H,Nat.mul_mod_left]
  have HD := Nat.div_eq_of_eq_mul_left HN H
  rw [← extractSequential_exact,extractSequential,if_pos HM,HD]
  rfl

theorem writer_trace (cap : ℕ) (C : Catalogue) (M : BitMachine) (m n : ℕ)
    (bits : List Bool) (H : bits.length = n*frameSize (m+2)) (h : Head)
    (w : Tape Mark) :
    let saved := Capture.memory (Arity.work m) w bits.reverse
    ∃ k ≤ writerClock m bits.length n, ∃ t,
      Trace (machine cap C M) k (computeState (build HeaderBuild.count) h saved []) t ∧
      (machine cap C M).halt t.control = true ∧ t.out.reverse = printed m n bits := by
  let saved := Capture.memory (Arity.work m) w bits.reverse
  let mem' := HeaderBuild.mem saved 0 m
  have hStart : HeaderBuild.mem saved m 0 = saved := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨a,ha,HA⟩ := HeaderBuild.build_trace saved h [] m 0
  have H₀ := build_lift cap C M HA
  have H₀' : Trace (machine cap C M) a (computeState (build HeaderBuild.count) h saved [])
      (computeState (build HeaderBuild.done) h mem' []) := by
    simpa only [Stacks.State.map,HeaderBuild.conf,zero_add,hStart,mem',computeState] using H₀
  have H₁ := header_enter cap C M h mem' []
  have hr : mem' raw = [] := by
    change HeaderBuild.mem saved 0 m raw = []
    rw [HeaderBuild.unchanged _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    rfl
  have ht : mem' tempWord = [] := by
    change HeaderBuild.mem saved 0 m tempWord = []
    rw [HeaderBuild.unchanged _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    rfl
  have ho : mem' output = (bits.map Mark.bit).reverse := by
    change HeaderBuild.mem saved 0 m output = _
    rw [HeaderBuild.unchanged _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact List.map_reverse ..
  obtain ⟨b,hb,ww,HB,hP⟩ := HeaderPrint.print_trace m bits h mem' []
    (HeaderBuild.arity_mem ..) (HeaderBuild.recovered_mem ..) (HeaderBuild.index_mem ..) ht hr
    (HeaderBuild.scratch_mem ..) ho
  rw [List.append_nil] at HB
  have H₂ := header_lift cap C M HB
  have H₃ := frames_enter cap C M h ww (rowHeader m (outputWidth m)).reverse
  obtain ⟨c,hc,HC⟩ := FrameCode.frames_trace m n ww h (rowHeader m (outputWidth m)).reverse bits H
  have HCs : FrameCode.state FrameCode.start ww h (rowHeader m (outputWidth m)).reverse m 0 (FrameCode.zeros m) bits =
      FrameCode.config FrameCode.start h ww (rowHeader m (outputWidth m)).reverse := by
    simp only [FrameCode.state,FrameCode.mem_prepared ww m bits hP]
  rw [HCs] at HC
  have H₄ := frames_lift cap C M HC
  have Hfinal := (((H₀'.append H₁).append H₂).append H₃).append H₄
  refine ⟨_,?_ ,_,Hfinal,rfl,?_⟩
  · unfold writerClock
    simp only [zero_add] at ha
    omega
  · simp only [Stacks.State.map,FrameCode.state,FrameCode.config,List.reverse_append,List.reverse_reverse,printed]

end Grid.GreedyRun.Physical
