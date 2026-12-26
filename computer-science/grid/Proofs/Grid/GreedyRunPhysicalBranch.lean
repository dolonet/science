import Grid.GreedyRunPhysicalPrint
import Grid.GreedyRunStreamTransfer

/-! Complete traces for the two branches. The optimizer is called once
on the large branch. Its output is stored and then printed as DNF. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Complexity Control
open Capture (Memory tracks)
open Stacks (Trace)

def arityClock (L : ℕ) := L*(4*L+5)+2*L+2

def smallClock (cap : ℕ) (C : Catalogue) := 2^cap+tableVolume C+3

def finishClock (L R : ℕ) :=
  L*(4*L+6)+1 + 1 + (9*L+3*R+17) + 1 +
    (R*(L*(10*(L+1)+17)+6*(L+1)+13)+1)

def stageClock (cap : ℕ) (C : Catalogue) (c d L : ℕ) :=
  let R := suppliedBudget c d L
  arityClock L+smallClock cap C+(8*R+2+finishClock L R)

theorem writerClock_le {m r n L R : ℕ} (hm : m ≤ L) (hr : r ≤ R) (hn : n ≤ R) :
    writerClock m r n ≤ finishClock L R := by
  have hw : outputWidth m ≤ L+1 := Nat.add_le_add_right ((Nat.log2_le_self m).trans hm) _
  unfold writerClock finishClock FrameCode.frameCap
  gcongr

theorem small_branch (cap : ℕ) (C : Catalogue) (M : BitMachine) (T : Truth) (h : Head)
    (Hsize : T.arity < cap) (V : Virtual.View T.bits ((T.bits.length:ℤ)-1) h)
    (answer : List Bool) (Hanswer : (lookup T.bits C).1 = some answer) :
    ∃ k ≤ smallClock cap C, ∃ t,
      Trace (machine cap C M) k
        (computeState (count (Arity.done (Arity.capped cap T.arity))) h (Arity.work T.arity) []) t ∧
      (machine cap C M).halt t.control = true ∧ t.out.reverse = answer := by
  have HN : T.bits.length ≤ 2^cap := by
    rw [T.full]
    exact Nat.pow_le_pow_right (by decide) Hsize.le
  obtain ⟨k,hk,h',H⟩ := Small.small_trace (2^cap) C T.bits answer h (Arity.work T.arity) Hanswer HN V
  have h₀ := small_enter cap C M T.arity Hsize h (Arity.work T.arity) []
  have h₁ := small_lift cap C M H
  refine ⟨1+k,?_ ,_,h₀.append h₁,rfl,?_⟩
  · unfold smallClock
    omega
  · exact List.reverse_reverse _

theorem large_branch (cap : ℕ) (C : Catalogue) (M : BitMachine) (c d : ℕ)
    (T : Truth) (h : Head) (Hsize : cap ≤ T.arity) (V : Virtual.View T.bits ((T.bits.length:ℤ)-1) h)
    (bits : List Bool) (ts : List (Template (T.arity+2)))
    (Hsource : (ordinary M c d (guardTable T).bits).1 = some bits)
    (Hparse : readTemplates (T.arity+2) bits = some ts) :
    ∃ k ≤ 8*suppliedBudget c d T.bits.length+2+finishClock T.bits.length (suppliedBudget c d T.bits.length),
      ∃ t, Trace (machine cap C M) k
        (computeState (count (Arity.done (Arity.capped cap T.arity))) h (Arity.work T.arity) []) t ∧
        (machine cap C M).halt t.control = true ∧ t.out.reverse = printed T.arity ts.length bits := by
  let R := suppliedBudget c d T.bits.length
  have hnonempty : 0 < T.bits.length := by rw [T.full]; exact Nat.pow_pos (by decide)
  have he : (guardTable T).bits.length = 4*T.bits.length := by rw [← guardBits_exact,guardBits_length]
  have HS : M.simulate R (M.initial (guardBits T.bits)) = some bits := by
    change M.simulate _ (M.initial (guardBits T.bits)) = some bits
    rw [guardBits_exact]
    change M.simulate (c*(4*T.bits.length+1)^d) (M.initial (guardTable T).bits) = some bits
    rw [← he]
    exact Hsource
  have hsize : bits.length ≤ R := by
    simpa only [BitMachine.initial,List.length_nil,zero_add] using M.simulate_length R _ bits HS
  have hinput : T.arity ≤ T.bits.length := by rw [T.full]; exact (Nat.lt_two_pow _).le
  obtain ⟨p,hp,u,HU,hU,hout⟩ := Virtual.proxy_trace_from_last M T.bits hnonempty R h V bits HS
  let src := Virtual.ready M .lowEven h (M.initial (guardBits T.bits))
  let saved := Arity.work T.arity
  obtain ⟨k,hk,HK⟩ := Capture.capture_trace (Virtual.proxy M) saved [] HU
  have h₀ := capture_enter cap C M T.arity Hsize h saved []
  have hs : (Capture.encode saved [] src).map (capture (cap:=cap) (C:=C) (M:=M)) =
      computeState (capture (sourceEntry M)) h saved [] := by
    simp only [Capture.encode,Virtual.ready,BitMachine.initial,Capture.ready,src,Stacks.State.map,Tape.ofHead,
      computeState,sourceEntry]
    congr 1
    funext j
    fin_cases j <;> rfl
  have h₁ := capture_lift cap C M HK
  change Trace (machine cap C M) k ((Capture.encode saved [] src).map capture)
    ((Capture.encode saved [] u).map capture) at h₁
  rw [hs] at h₁
  have hc : (Capture.machine (Virtual.proxy M)).halt (Capture.ready u.control u.work.cell) = true := hU
  have ho : u.out = bits.reverse := by rw [← hout,List.reverse_reverse]
  have h₂ := build_enter cap C M (Capture.ready u.control u.work.cell) hc u.input
    (Capture.memory saved u.work bits.reverse) []
  have h₁' : Trace (machine cap C M) k (computeState (capture (sourceEntry M)) h saved [])
      (computeState (capture (Capture.ready u.control u.work.cell)) u.input
        (Capture.memory saved u.work bits.reverse) []) := by
    simpa only [Capture.encode,Stacks.State.map,computeState,ho] using h₁
  have HB := readTemplates_count Hparse
  obtain ⟨l,hl,t,HT,hend,hO⟩ := writer_trace cap C M T.arity ts.length bits HB.1.symm u.input u.work
  refine ⟨1+k+1+l,?_ ,t,((h₀.append h₁').append h₂).append HT,hend,hO⟩
  have hW := writerClock_le hinput hsize (HB.2.trans hsize)
  change 1+k+1+l ≤ 8*R+2+finishClock T.bits.length R
  omega

end Grid.GreedyRun.Physical
