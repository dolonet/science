import Grid.SingleSteps

/-! A fixed compiler output works for all pairs. The backward implication
does not require any bound on the time or the guessed string. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def Executes (f : Bits × Bits → Bool) (C e : ℕ) :=
  ∀ x w : Bits, ∃ n ≤ C*(x.length+w.length+1)^e,
    (f (x,w) = true → (program P pick).accepts (n+1) (ready P x w)) ∧
    ∀ t, (program P pick).accepts t (ready P x w) → f (x,w) = true

theorem compiler {f : Bits × Bits → Bool} (hf : FiniteProgram.Realized f) (c : A) :
    ∃ (k : ℕ) (P : Block (k+2) Bool) (C e : ℕ), Executes P pick f C e := by
  obtain ⟨k,P,C,e,H⟩ := SingleBlock.compiled_tape hf
  refine ⟨k,P,C,e,fun x w => ?_⟩
  obtain ⟨n,hn,last,t',hs,_⟩ := H x w _ (loaded_ok P x w)
  obtain ⟨q,g,h⟩ := follows_steps P pick hs silent_empty (stored_loaded _)
  change Follows (program P pick) n (ready P x w) (result P (f (x,w)) q g) at h
  refine ⟨n,hn,fun he => ?_,fun r hr => ?_⟩
  · rw [he] at h
    exact h.run c (success P pick q g c)
  · obtain ⟨j,_,hj⟩ := h.invert hr
    cases he : f (x,w) with
    | true => rfl
    | false =>
      rw [he] at hj
      exact False.elim (failure P pick q g j hj)

open BudgetRun

def cost (x w : Bits) (n : ℕ) :=
  2+x.length+1+(w.length+(1+((words x w).length+1+(n+1))))

theorem polynomial (K d C e : ℕ) :
    ∃ U v : ℕ, ∀ (x w : Bits) (n : ℕ), w.length ≤ K*(x.length+1)^d →
      n ≤ C*(x.length+w.length+1)^e → cost x w n ≤ U*(x.length+1)^v := by
  have hw := bound_mul (bound_const K) (bound_pow d (bound_add bound_first (bound_const 1)))
  have hs := bound_add (bound_add bound_first hw) (bound_const 1)
  have hn := bound_mul (bound_const C) (bound_pow e hs)
  obtain ⟨U,v,h⟩ := bound_add (bound_add (bound_mul (bound_const 2) hs) hn) (bound_const 6)
  refine ⟨U,v,fun x w n hW hN => ?_⟩
  specialize h x.length 0
  rw [Nat.add_zero] at h
  dsimp only at h
  have hn' := hN.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hW x.length) 1) e))
  simp only [cost,words,List.length_append,List.length_map,List.length_singleton]
  omega

end Grid.SingleTape
