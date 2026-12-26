import Grid.ClosedAddFrom

/-! Multiplication is repeated exact addition with a physical binary loop
counter. The hypotheses keep the iteration and result words in range. -/
namespace Grid.Closed.Register
open Code Macro CircuitTape

def mulStep (dst saved count scratch : Fin r) : Code r := addFrom dst saved scratch ≫ₛ decrement count

theorem mul_iterations (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {dst saved count scratch : Fin r} (hd : dst ≠ saved) (hc : dst ≠ count) (hh : dst ≠ scratch)
    (hs : saved ≠ count) (ht : saved ≠ scratch) (hch : count ≠ scratch)
    (hf : v dst + v saved * v count < 2^w) :
    ∃ u : Values r, Fits u w ∧ u dst = v dst + v saved * v count ∧ u count = 0 ∧
      (∀ j, j ≠ dst → j ≠ count → j ≠ scratch → u j = v j) ∧
      Iterations count (mulStep dst saved count scratch) (bank input w v) [] (bank input w u) := by
  generalize he : v count = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hz : n = 0
    · refine ⟨v,hv,?_,he.trans hz,fun _ _ _ _ => rfl,.stop (bank_AtWord ..) ?_⟩
      · rw [hz,mul_zero,Nat.add_zero]
      · rw [digits_value _ _ (hv count),he,hz]
    · have hpos : 0 < v count := by omega
      have hnext : v count - 1 + 1 = v count := by omega
      have heq : v saved * v count = v saved * (v count-1) + v saved := by
        conv_lhs => rw [← hnext,Nat.mul_succ]
      have addFits : v dst+v saved < 2^w := by
        calc
          v dst+v saved ≤ v dst+(v saved*(v count-1)+v saved) := Nat.add_le_add_left (Nat.le_add_left ..) _
          _ < 2^w := by rwa [← heq]
      let a := Function.update (Function.update v dst (v dst+v saved)) scratch 0
      let b := Function.update a count (a count-1)
      have ha : Fits a w := updates_fit (updates_fit hv dst _ addFits) scratch 0 (Nat.two_pow_pos w)
      have hb : Fits b w := updates_fit ha count _ ((Nat.sub_le ..).trans_lt (ha count))
      have hadd := addFrom_changes input w v hv hh ht addFits
      have hdec := dec_changes input w a ha count
      have hn : b count < n := by simp [b,a,hch,hc.symm,he]; omega
      have hbtotal : b dst + b saved * b count = v dst + v saved * v count := by
        simp [b,a,hc,hh,hch,hs,ht,hd.symm,hc.symm]
        rw [heq]
        omega
      obtain ⟨u,hu,huv,huz,hKeep,hLoop⟩ := ih (b count) hn b hb (hbtotal ▸ hf) rfl
      refine ⟨u,hu,huv.trans (hbtotal.trans (by rw [he])),huz,?_,?_⟩
      · intro j hd' hc' hh'
        rw [hKeep j hd' hc' hh']
        simp [b,a,hd',hc',hh']
      · have hp : 0 < littleValue (digits w (v count)) := by rwa [digits_value _ _ (hv count)]
        exact .step (bank_AtWord ..) hp (hadd.seq hdec) hLoop

theorem times_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    {dst lhs rhs saved count scratch : Fin r}
    (hd : dst ≠ saved) (hc : dst ≠ count) (hh : dst ≠ scratch)
    (hs : saved ≠ count) (ht : saved ≠ scratch) (hch : count ≠ scratch)
    (hl : lhs ≠ saved) (hr : rhs ≠ count) (hr' : rhs ≠ saved) (hf : v lhs * v rhs < 2^w) :
    ∃ u : Values r, Fits u w ∧ u dst = v lhs * v rhs ∧
      (∀ j, j ≠ dst → j ≠ saved → j ≠ count → j ≠ scratch → u j = v j) ∧
      Changes (times dst lhs rhs saved count scratch) input w v [] u := by
  let a := Function.update v saved (v lhs)
  let b := Function.update a count (a rhs)
  let c := Function.update b dst 0
  have ha := updates_fit hv saved (v lhs) (hv lhs)
  have hb := updates_fit ha count (a rhs) (ha rhs)
  have hC := updates_fit hb dst 0 (Nat.two_pow_pos w)
  have he : c dst+c saved*c count = v lhs*v rhs := by simp [c,b,a,hd.symm,hc.symm,hs,hr']
  obtain ⟨u,hu,huv,_,hKeep,hLoop⟩ := mul_iterations input w c hC hd hc hh hs ht hch (he ▸ hf)
  refine ⟨u,hu,huv.trans he,?_,?_⟩
  · intro j h₁ h₂ h₃ h₄
    rw [hKeep j h₁ h₃ h₄]
    simp [c,b,a,h₁,h₂,h₃]
  · exact (copy_changes input w v hl).seq ((copy_changes input w a hr).seq
      ((erase_changes input w b dst).seq hLoop.eval))

end Grid.Closed.Register
