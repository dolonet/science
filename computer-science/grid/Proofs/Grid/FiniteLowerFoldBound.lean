import Grid.FiniteLowerBasic
import Grid.FiniteLoop

/-! Bound the bit-stack loop by counting actual calls. The list
endpoint is available to the controller as a closing symbol. The
semantic state-size allowance from Code.safe bounds each call input. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun BudgetRun
variable {α β γ : Type} [Data α] [Data β] [Data γ]
variable {k : ℕ}

structure FoldStages (f : α × β × γ → γ) where
  step : Block k (Option Unit)
  state : α → List β → γ → Ports k
  finish : γ → Ports k
  time : ℕ → ℕ
  finalTime : ℕ → ℕ
  time_poly : Poly time
  final_poly : Poly finalTime
  more : ∀ c x xs s M, width (c,x::xs,s) ≤ M →
    ∃ n ≤ time M, step.Run n (state c (x::xs) s) none (state c xs (f (c,x,s)))
  stop : ∀ c s M, width (c,s) ≤ M →
    ∃ n ≤ finalTime M, step.Run n (state c [] s) (some ()) (finish s)

def stateAllowance (K d M : ℕ) := stateCap K d M

theorem stateAllowance_poly (K d : ℕ) : Poly (stateAllowance K d) :=
  bound_add bound_first (bound_mul bound_first (bound_mul (bound_const K)
    (bound_pow d (bound_add bound_first (bound_const 1)))))

theorem FoldStages.runWithAllowance {f : α × β × γ → γ} (F : FoldStages (k:=k) f)
    (K d M : ℕ) (inc : Increments f K d) (c : α) (xs : List β) (s : γ)
    (hc : width c+width xs ≤ M) (hs : width s+xs.length*extra K d M ≤ stateAllowance K d M) :
    ∃ t ≤ xs.length*F.time (M+stateAllowance K d M)+F.finalTime (M+stateAllowance K d M),
      F.step.cycle.Run t (F.state c xs s) ()
        (F.finish (xs.foldl (fun u x => f (c,x,u)) s)) := by
  induction xs generalizing s with
  | nil =>
    have H : width c+width s ≤ M+stateAllowance K d M := by
      exact Nat.add_le_add (by omega) ((Nat.le_add_right _ _).trans hs)
    obtain ⟨n,hn,hN⟩ := F.stop c s _ H
    exact ⟨n,by simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add] using hn,Block.cycle_stop _ hN⟩
  | cons x xs ih =>
    have hc' := hc
    rw [cons_width] at hc'
    rw [List.length_cons,Nat.succ_mul] at hs
    have H₀ := hc
    have H₁ : width s ≤ stateAllowance K d M := (Nat.le_add_right _ _).trans hs
    have H := Nat.add_le_add H₀ H₁
    obtain ⟨n,hn,hN⟩ := F.more c x xs s _ (by simpa only [pair_width,Nat.add_assoc] using H)
    have hG := inc c x s
    have hB : width (f (c,x,s)) ≤ width s+extra K d M := by
      apply hG.trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) d)) _
    obtain ⟨m,hm,hM⟩ := ih (f (c,x,s)) (by omega) (by omega)
    have ht := Block.cycle_more _ hN hM
    refine ⟨n+m,?_,ht⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem FoldStages.polynomial {f : α × β × γ → γ} (F : FoldStages (k:=k) f)
    (K d : ℕ) (inc : Increments f K d) :
    ∃ A e : ℕ, ∀ (c : α) (xs : List β) (s : γ),
      ∃ n ≤ A*(width (c,xs,s)+1)^e,
        F.step.cycle.Run n (F.state c xs s) ()
          (F.finish (accumulate f (c,xs,s))) := by
  let cap (M : ℕ) := M+stateAllowance K d M
  have hc : Poly cap := bound_add bound_first (stateAllowance_poly K d)
  let t (M : ℕ) := M*F.time (cap M)+F.finalTime (cap M)
  have ht : Poly t := bound_add (bound_mul bound_first (bound_comp F.time_poly hc))
    (bound_comp F.final_poly hc)
  obtain ⟨A,e,hA⟩ := ht
  refine ⟨A,e,fun c xs s => ?_⟩
  let M := width (c,xs,s)
  have hM : width c+width xs+width s = M := by simp [M,Nat.add_assoc]
  have hL : xs.length ≤ M := (length_le xs).trans (by omega)
  obtain ⟨n,hn,H⟩ := F.runWithAllowance K d M inc c xs s (by omega) (by
    unfold stateAllowance stateCap
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hL))
  have hk : n ≤ t M := hn.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hL) le_rfl)
  exact ⟨n,hk.trans (by simpa only [Nat.add_zero] using hA M 0),H⟩

end Grid.FiniteLower
