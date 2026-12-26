import Grid.FiniteLowerMoves

/-! Initial structural operations and the output-size estimate for
composition. The estimate follows from the actual stack instructions. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Bounded Trace bounded_step)

variable {α β : Type} [a : Data α] [b : Data β]

theorem bounded_trace {S : Type} {k : ℕ} {M : GreedyRun.Stacks.Machine S Symbol k}
    {n : ℕ} {s t : GreedyRun.Stacks.State S Symbol k}
    (H : Trace M n s t) (cap : ℕ) (h : Bounded s cap) : Bounded t (cap+n) := by
  induction H generalizing cap with
  | nil => simpa only [Nat.add_zero] using h
  | cons _ _ ih => simpa only [Nat.add_right_comm cap 1] using ih (cap+1) (bounded_step M h)

theorem Implementation.outputSize {f : α → β} (p : Implementation f) (x : α) :
    width (f x)+1 ≤ coefficient a*(width x+1)+p.factor*(width x+1)^p.exponent := by
  let h := Head.readInput []
  obtain ⟨n,hn,H⟩ := p.runs x h []
  have h₀ : Bounded (Block.state (Sum.inl p.code.entry : p.code.Label ⊕ Unit)
      (⟨h,startStack p.extra a x,[]⟩ : Ports (p.extra+2))) (encode a x).length := by
    intro j
    by_cases hj : j = 0
    · subst j; simp [startStack,Block.state]
    · simp [startStack,Block.state,Memory.write_other _ hj]
  have H' := bounded_trace H _ h₀ (1 : Fin (p.extra+2))
  change (endStack p.extra b (f x) 1).length ≤ _ at H'
  rw [endStack,Memory.write_same] at H'
  exact (lower_length b (f x)).trans (H'.trans (Nat.add_le_add (upper_length a x) hn))

def Implementation.ident : Implementation (fun x : α => x) where
  extra := 1
  code := Block.moveAll 0 2 1
  factor := 4*coefficient a+2
  exponent := 1
  runs := by
    intro x h out
    let s : Ports 3 := ⟨h,startStack 1 a x,out⟩
    have H := Block.moveAll_distinct (src:=0) (tmp:=2) (dest:=1) (by decide) (by decide) (by decide) s
      (show s.stack 2 = [] from Memory.write_other _ (by decide : (2 : Fin 3) ≠ 0) (encode a x))
    have ht : s.stack 0 = encode a x := by simp [s,startStack]
    have ho : s.stack 1 = [] := Memory.write_other _ (by decide : (1 : Fin 3) ≠ 0) (encode a x)
    have H' : (s.write 0 []).write 1 (encode a x) = ⟨h,endStack 1 a x,out⟩ := by
      simp [s,startStack,endStack,Ports.write]
    rw [ht,ho,List.append_nil,H'] at H
    refine ⟨_,?_,H⟩
    have hu := upper_length a x
    have := Nat.mul_le_mul_left 4 hu
    simp only [pow_one,Nat.add_mul,Nat.mul_assoc]
    have hn := Nat.mul_le_mul_left 2 (show 1 ≤ width x+1 by omega)
    simp only [Nat.mul_one] at hn
    omega

def Implementation.constant (value : β) : Implementation (fun _ : α => value) where
  extra := 0
  code := (Block.clear 0).sequence (Block.put 1 (encode b value))
  factor := coefficient a+(encode b value).length+2
  exponent := 1
  runs := by
    intro x h out
    let s := (⟨h,startStack 0 a x,out⟩ : Ports 2)
    have H := Block.clear_run 0 s
    have H' := Block.put_run 1 (encode b value) (s.write 0 [])
    have hs : s.stack 0 = encode a x := by simp [startStack,s]
    have hs' : s.write 0 [] = (⟨h,fun _ => [],out⟩ : Ports 2) := by
      simp [startStack,Ports.write,Memory.write,s]
    rw [hs,hs'] at H
    rw [hs'] at H'
    have G := Block.sequence_run _ _ H H'
    simp only [List.append_nil] at G
    refine ⟨_,?_,G⟩
    simp only [pow_one,Nat.add_mul]
    have ha := upper_length a x
    have hb := Nat.mul_le_mul_left (encode b value).length (show 1 ≤ width x+1 by omega)
    have hh := Nat.mul_le_mul_left 2 (show 1 ≤ width x+1 by omega)
    simp only [Nat.mul_one] at hb hh
    omega

end Grid.FiniteLower
