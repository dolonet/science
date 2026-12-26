import Grid.RSpaceMeter

/-! Replay the verified control trace through the measured binary
services. The meter accumulates only when a transition is executed,
and is observational: the program never reads it when choosing a step. -/
namespace Grid.Register.RSpace
open BudgetRun

def measuredRun (I : Input) (w : ℕ) : ℕ → Configuration → ℕ → Option (ℕ × ℕ)
  | 0,⟨.return v,[]⟩,c => some (v,c)
  | 0,_,_ => none
  | n+1,s,c =>
    let x := service I w s
    match x.result with
    | some t => measuredRun I w n t (c+x.passes)
    | none => match s with | ⟨.return v,[]⟩ => some (v,c) | _ => none

theorem Trace.measured {I : Input} {w A r n : ℕ} {u t : Configuration} {v : ℕ}
    (h : Trace I A r n u t) (ht : t = ret v []) (hi : I.Short A) (hw : A < 2^w) (h1 : 1 ≤ A)
    (fuel c : ℕ) (hf : n ≤ fuel) :
    ∃ spend ≤ n*(20*(A+1)), measuredRun I w fuel u c = some (v,c+spend) := by
  induction h generalizing fuel c with
  | here _ =>
    rw [ht]
    exact ⟨0,by simp,by cases fuel <;> simp [measuredRun,service,transition]⟩
  | @step n s t z hs he h ih =>
    have he' := step_exact I w A r s t hi hw h1 hs h.first he
    have hb := step_passes I w A r s hi hw h1 hs
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨d,hd,E⟩ := ih ht k (c+(service I w s).passes) (by omega)
      refine ⟨(service I w s).passes+d,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · simp only [measuredRun,he',E,Nat.add_assoc]

def measuredAt (I : Input) (w : ℕ) : ℕ → Configuration → Option Configuration
  | 0,s => some s
  | n+1,s => (service I w s).result.bind (measuredAt I w n)

theorem Trace.measuredAt_eq {I : Input} {w A r n : ℕ} {u v : Configuration}
    (h : Trace I A r n u v) (hi : I.Short A) (hw : A < 2^w) (h1 : 1 ≤ A)
    (j : ℕ) (hj : j ≤ n) : measuredAt I w j u = stateAt I j u := by
  induction h generalizing j with
  | here =>
    have he : j=0 := by omega
    subst j
    rfl
  | @step n s t z hs he h ih =>
    cases j with
    | zero => rfl
    | succ k =>
      rw [measuredAt,stateAt,step_exact I w A r s t hi hw h1 hs h.first he,he,
        Option.some_bind,Option.some_bind]
      exact ih k (by omega)

def bitCharge (w passes : ℕ) := (w+1)*passes

theorem measured_bounds (p : Expr) (K d : ℕ) :
    ∃ T e C W : ℕ, ∀ s : Store, Small s (need p) (K*(s.input.length+1)^d) →
      let fuel := allowance p (K*(s.input.length+1)^d)
      let width := W*(s.input.length+2).size
      let start := enter p (snapshot s (need p)) []
      ∃ c ≤ T*(s.input.length+1)^e,
        (∃ passes, c = bitCharge width passes ∧
          measuredRun (Input.from s) width fuel start 0 = some (p.eval s,passes)) ∧
        ∃ n ≤ fuel, ∀ j ≤ n, ∀ t, measuredAt (Input.from s) width j start = some t →
          (packed width t).length ≤ C*(s.input.length+2).size ∧
          ∀ v ∈ live t, v < 2^width := by
  have hm := bound_mul (bound_const K) (bound_pow d (bound_add bound_first (bound_const 1)))
  have hfuel := bound_comp (allowance_poly p) hm
  have hfuel' := hfuel
  obtain ⟨P,k,hP⟩ := hfuel'
  let w := P.size+k
  have hm' := bound_add (bound_mul (bound_const w) (bound_add bound_first (bound_const 2))) (bound_const 1)
  have hpass := bound_mul (bound_const 20) (bound_add hfuel (bound_const 1))
  obtain ⟨T,e,hT⟩ := bound_mul hm' (bound_mul hfuel hpass)
  refine ⟨T,e,room (depth p) (need p)*w,w,?_⟩
  intro s hs
  let M := K*(s.input.length+1)^d
  let A := allowance p M
  let width := w*(s.input.length+2).size
  have hA : A ≤ P*(s.input.length+1)^k := by simpa only [Nat.add_zero] using hP s.input.length 0
  have hw : A < 2^width := hA.trans_lt (pow_wordWidth P k s.input.length)
  have hM : M ≤ A := (Nat.le_succ M).trans (allowance_base p M)
  have hi : (Input.from s).Short A := (show (Input.from s).Short M from ⟨hs.1,hs.2.1⟩).raise hM
  have h1 : 1 ≤ A := (Nat.succ_le_succ (Nat.zero_le M)).trans (allowance_base p M)
  obtain ⟨_,n,hn,H,_⟩ := closed_run p s M hs
  obtain ⟨pass,hpass,E⟩ := H.measured rfl hi hw h1 A 0 hn
  have hc : bitCharge width pass ≤ (w*(s.input.length+2)+1)*(A*(20*(A+1))) := by
    have ws : (s.input.length+2).size ≤ s.input.length+2 := Nat.size_le.mpr (Nat.lt_two_pow _)
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left _ ws))
      (hpass.trans (Nat.mul_le_mul_right _ hn))
  refine ⟨bitCharge width pass,hc.trans (by simpa only [Nat.add_zero] using hT s.input.length 0),
    ⟨pass,rfl,by simpa only [zero_add] using E⟩, n,hn,?_⟩
  intro j hj t ht
  have h := H.observe j hj t ((H.measuredAt_eq hi hw h1 j hj).symm.trans ht)
  have hm := (packed_words width t _ _ h hw).1
  exact ⟨hm.trans_eq (Nat.mul_assoc ..).symm,fun v hv => (h.2 v hv).trans_lt hw⟩

end Grid.Register.RSpace
