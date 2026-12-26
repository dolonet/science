import Grid.SingleBlockInvoke

/-! Lift a trace to the one-work-tape simulator from any physical
representation of its starting stacks. Keep the exact ending
controller label and stack contents, as well as the step count. -/
namespace Grid.SingleBlock
open FiniteLower ApproxRun GreedyRun.Control FiniteProgram BudgetRun
open GreedyRun.Stacks (Bounded Trace Cell physical tapeMachine base tape_step bounded_step)
variable {S : Type} {k : ℕ}

theorem exact_tape_trace {M : GreedyRun.Stacks.Machine S Symbol k}
    {s u : GreedyRun.Stacks.State S Symbol k} {n : ℕ} (H : Trace M n s u)
    (t : Tape (Cell Symbol k)) (h : physical s t) (cap : ℕ) (hb : Bounded s cap) :
    ∃ m ≤ n*(2*(cap+n)+4), ∃ t', Steps (tapeMachine M) m (base s t) (base u t') ∧
      physical u t' := by
  induction H generalizing t cap with
  | nil => exact ⟨0,by simp,t,.nil _,h⟩
  | @cons n₀ s u hs _ ih =>
    obtain ⟨l,hl,v,HV,hv⟩ := tape_step M s t hs h cap hb
    obtain ⟨m,hm,t',HT,ht⟩ := ih v hv (cap+1) (bounded_step M hb)
    refine ⟨l+m,?_,t',HV.append HT,ht⟩
    rw [show cap+1+n₀ = cap+(n₀+1) by omega] at hm
    rw [Nat.succ_mul]
    omega

private theorem lift_clock (K d : ℕ) :
    ∃ A e : ℕ, ∀ m n : ℕ, n ≤ K*(m+1)^d →
      n*(2*((m+1)+n)+4) ≤ A*(m+1)^e := by
  let t (m : ℕ) := K*(m+1)^d
  let bound (m : ℕ) := t m*(2*((m+1)+t m)+4)
  have ht : Poly t := bound_mul (bound_const K) (bound_pow d (bound_add bound_first (bound_const 1)))
  have hb : Poly bound :=
    bound_mul ht (bound_add (bound_mul (bound_const 2) (bound_add
      (bound_add bound_first (bound_const 1)) ht)) (bound_const 4))
  obtain ⟨A,e,hA⟩ := hb
  refine ⟨A,e,fun m n hn => ?_⟩
  have H : n*(2*((m+1)+n)+4) ≤ bound m :=
    Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hn _)) 4)
  exact H.trans (by simpa only [Nat.add_zero] using hA m 0)

theorem compiled_tape {f : Bits × Bits → Bool} (hf : Realized f) :
    ∃ (k : ℕ) (P : Block (k+2) Bool) (K d : ℕ), ∀ (x w : Bits) (t : Tape (Cell Symbol (k+2))),
      physical (Block.state (.inl P.entry : P.Label ⊕ Bool) (before k x w)) t →
      ∃ n ≤ K*(x.length+w.length+1)^d, ∃ (last : Ports (k+2)) (t' : Tape (Cell Symbol (k+2))),
        Steps (tapeMachine P.machine) n
          (base (Block.state (.inl P.entry : P.Label ⊕ Bool) (before k x w)) t)
          (base (Block.state (.inr (f (x,w)) : P.Label ⊕ Bool) last) t') ∧
        physical (Block.state (.inr (f (x,w)) : P.Label ⊕ Bool) last) t' := by
  obtain ⟨k,P,A,e,HP⟩ := compiled hf
  obtain ⟨K,d,hK⟩ := lift_clock A e
  refine ⟨k,P,K,d,fun x w t ht => ?_⟩
  obtain ⟨m,hm,last,H⟩ := HP x w
  have hb : Bounded (Block.state (.inl P.entry : P.Label ⊕ Bool) (before k x w))
      (x.length+w.length+1) := initial_bounded k x w
  obtain ⟨n,hn,t',H',hT⟩ := exact_tape_trace H t ht _ hb
  exact ⟨n,hn.trans (hK (x.length+w.length) m hm),last,t',H',hT⟩

end Grid.SingleBlock
