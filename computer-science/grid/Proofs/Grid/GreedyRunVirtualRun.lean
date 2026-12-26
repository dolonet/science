import Grid.GreedyRunVirtualMicro

/-! Simulate the original clocked optimizer on the virtual guarded
input. Work operations are the optimizer's original work operations;
its raw output is emitted in order. -/
namespace Grid.GreedyRun.Virtual
open ApproxRun Control

private def searching (M : BitMachine) (h : Head) : Config (ProxyState M) Mark :=
  ⟨none,h,Tape.empty .blank,[]⟩

private theorem seek (M : BitMachine) (bits : List Bool) (n : ℕ) (p : ℤ) (h : Head)
    (hp : 0 ≤ p) (L : p+n = (bits.length : ℤ)) (V : View bits p h) :
    ∃ h', Steps (proxy M) (n+1) (searching M h)
        (ready M .lowEven h' (M.initial (guardBits bits))) ∧
      View bits ((bits.length:ℤ)-1) h' := by
  induction n generalizing p h with
  | zero =>
    have he : p = (bits.length : ℤ) := by omega
    have hb : blank h.cell = true := by rw [V.current]; exact (blank_readAt bits p).mpr (.inr (by omega))
    refine ⟨h.move .left,?_ ,?_⟩
    · have hstep : (proxy M).step (searching M h) =
          ready M .lowEven (h.move .left) (M.initial (guardBits bits)) := by
        simp [Machine.step,searching,proxy,hb,ready,BitMachine.initial,Tape.ofHead,Tape.empty,
          Tape.move,Config.push]
      rw [← hstep]
      exact Steps.single rfl
    · simpa only [he,offset,sub_eq_add_neg] using V.move .left
  | succ n ih =>
    have hb : blank h.cell ≠ true := by
      intro e
      rw [V.current] at e
      rcases (blank_readAt bits p).mp e with e | e <;> omega
    obtain ⟨h',hs,hh⟩ := ih (p+1) (h.move .right) (by omega) (by omega) (V.move .right)
    have hstep : (proxy M).step (searching M h) = searching M (h.move .right) := by
      simp [Machine.step,searching,proxy,hb,Tape.empty,Tape.move,Config.push]
    refine ⟨h',Steps.cons (s:=searching M h) rfl ?_,hh⟩
    rwa [hstep]

private theorem simulation (M : BitMachine) (bits : List Bool) (hn : 0 < bits.length)
    (fuel : ℕ) (s : Execution M) (h : Head) (v p : ℤ) (z : Zone)
    (V : View (guardBits bits) v s.input) (P : View bits p h)
    (I : invariant bits.length z v p) (out : List Bool)
    (hs : M.simulate fuel s = some out) :
    ∃ k ≤ 2*fuel, ∃ t, Steps (proxy M) k (ready M z h s) t ∧
      (proxy M).halt t.control = true ∧ t.out.reverse = out := by
  induction fuel generalizing s h v p z with
  | zero =>
    unfold BitMachine.simulate at hs
    split at hs
    · rename_i hz
      exact ⟨0,le_rfl,ready M z h s,.nil _,hz,Option.some.inj hs⟩
    · contradiction
  | succ fuel ih =>
    by_cases hz : M.halt s.state = true
    · refine ⟨0,Nat.zero_le _,ready M z h s,.nil _,hz,?_⟩
      simpa only [BitMachine.simulate,hz,if_true,Option.some.injEq] using hs
    · have hz' : M.halt s.state = false := Bool.eq_false_of_not_eq_true hz
      simp only [BitMachine.simulate,hz,if_false] at hs
      let a := M.next s.state s.input.cell s.work.cell
      let H := headStep z h a.inputMove
      let Q := stepPos bits z p a.inputMove
      obtain ⟨u,hu,hu',hv,hP,hI⟩ := virtual_step M bits hn s h v p z hz' V P I
      obtain ⟨k,hk,t,ht,hend,hout⟩ := ih (M.step s) H.2 (v+offset a.inputMove) Q.2 H.1 hv hP hI hs
      exact ⟨u+k,by omega,t,hu'.append ht,hend,hout⟩

theorem proxy_trace_from_last (M : BitMachine) (bits : List Bool) (hn : 0 < bits.length)
    (fuel : ℕ) (h : Head) (V : View bits ((bits.length:ℤ)-1) h) (out : List Bool)
    (hs : M.simulate fuel (M.initial (guardBits bits)) = some out) :
    ∃ k ≤ 2*fuel, ∃ t,
      Steps (proxy M) k (ready M .lowEven h (M.initial (guardBits bits))) t ∧
      (proxy M).halt t.control = true ∧ t.out.reverse = out := by
  have I : invariant bits.length .lowEven 0 ((bits.length:ℤ)-1) :=
    ⟨by omega,by omega,rfl,by simp⟩
  exact simulation M bits hn fuel (M.initial (guardBits bits)) h 0 _ .lowEven (View.initial _) V I out hs

theorem proxy_trace (M : BitMachine) (bits : List Bool) (hn : 0 < bits.length)
    (fuel : ℕ) (out : List Bool)
    (hs : M.simulate fuel (M.initial (guardBits bits)) = some out) :
    ∃ k ≤ bits.length+1+2*fuel, ∃ t, Steps (proxy M) k ((proxy M).init bits) t ∧
      (proxy M).halt t.control = true ∧ t.out.reverse = out := by
  obtain ⟨h,hh,hV⟩ := seek M bits bits.length 0 (Head.readInput bits) (by omega)
    (by omega) (View.initial bits)
  have hI : invariant bits.length .lowEven 0 ((bits.length:ℤ)-1) := by
    refine ⟨by omega,by omega,rfl,?_⟩
    simp
  obtain ⟨k,hk,t,ht,hend,hout⟩ := simulation M bits hn fuel (M.initial (guardBits bits)) h 0
    ((bits.length:ℤ)-1) .lowEven
    (View.initial _) hV hI out hs
  exact ⟨bits.length+1+k,by omega,t,hh.append ht,hend,hout⟩

theorem proxy_ordinary (M : BitMachine) (c d : ℕ) (bits : List Bool) (hn : 0 < bits.length)
    (out : List Bool) (h : (M.run c d (guardBits bits)).1 = some out) :
    (((proxy M).toBit).run (2*c*4^d+1) (max 1 d) bits).1 = some out := by
  let fuel := c*((guardBits bits).length+1)^d
  let next := (2*c*4^d+1)*(bits.length+1)^(max 1 d)
  obtain ⟨k,hk,t,ht,hend,hout⟩ := proxy_trace M bits hn fuel out h
  have hN : 1 ≤ bits.length+1 := Nat.succ_pos _
  have hB : 4*bits.length+1 ≤ 4*(bits.length+1) := by omega
  have hT : fuel ≤ c*4^d*(bits.length+1)^d := by
    simp only [fuel,guardBits_length]
    apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hB d)).trans_eq
    rw [Nat.mul_pow,Nat.mul_assoc]
  have hf : 2*fuel ≤ (2*c*4^d)*(bits.length+1)^(max 1 d) := by
    apply (Nat.mul_le_mul_left 2 hT).trans
    have hP := Nat.pow_le_pow_right hN (le_max_right 1 d)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*c*4^d) hP
  have hl : bits.length+1 ≤ (bits.length+1)^(max 1 d) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (le_max_left 1 d)
  have hn' : k ≤ next := by
    change k ≤ (2*c*4^d+1)*(bits.length+1)^(max 1 d)
    rw [Nat.add_mul,one_mul]
    omega
  have hr := ht.result hend (next-k)
  rw [Nat.add_sub_of_le hn',hout] at hr
  change (proxy M).toBit.simulate next ((proxy M).toBit.initial bits) = _
  rw [(proxy M).toBit_init rfl,(proxy M).toBit_simulate rfl]
  exact hr

end Grid.GreedyRun.Virtual
