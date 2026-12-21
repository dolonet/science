import Mathlib.Computability.TMComputable

namespace Andreev.Bit

open Turing
open Function

private abbrev PipeAlphabet (a b : FinTM2) : a.K ⊕ b.K → Type
  | .inl k => a.Γ k
  | .inr k => b.Γ k

private abbrev PipeLabel (a b : FinTM2) :=
  a.Λ ⊕ (Option (a.Γ a.k₁) ⊕ b.Λ)

private abbrev PipeState (a b : FinTM2) :=
  a.σ × b.σ × Option (a.Γ a.k₁)

private abbrev PipeStmt (a b : FinTM2) :=
  TM2.Stmt (PipeAlphabet a b) (PipeLabel a b) (PipeState a b)

private abbrev PipeCfg (a b : FinTM2) :=
  TM2.Cfg (PipeAlphabet a b) (PipeLabel a b) (PipeState a b)

-- The first machine's halt and each symbol transfer peek within their own step.
-- The resulting label supplies a concrete symbol for the next push.
private def transferNext (a b : FinTM2) : PipeStmt a b :=
  .peek (.inl a.k₁) (fun s x => (s.1, s.2.1, x))
    (.goto fun s => .inr (.inl s.2.2))

private def liftLeft (a b : FinTM2) : a.Stmt → PipeStmt a b
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftLeft a b q)
  | .peek k f q => .peek (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeft a b q)
  | .pop k f q => .pop (.inl k) (fun s x => (f s.1 x, s.2)) (liftLeft a b q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftLeft a b q)
  | .branch f q r => .branch (fun s => f s.1) (liftLeft a b q) (liftLeft a b r)
  | .goto f => .goto fun s => .inl (f s.1)
  | .halt => transferNext a b

private def liftRight (a b : FinTM2) : b.Stmt → PipeStmt a b
  | .push k f q => .push (.inr k) (fun s => f s.2.1) (liftRight a b q)
  | .peek k f q => .peek (.inr k) (fun s x => (s.1, f s.2.1 x, s.2.2)) (liftRight a b q)
  | .pop k f q => .pop (.inr k) (fun s x => (s.1, f s.2.1 x, s.2.2)) (liftRight a b q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftRight a b q)
  | .branch f q r => .branch (fun s => f s.2.1) (liftRight a b q) (liftRight a b r)
  | .goto f => .goto fun s => .inr (.inr (f s.2.1))
  | .halt => .halt

private def transfer (a b : FinTM2) (c : a.Γ a.k₁ → b.Γ b.k₀) :
    Option (a.Γ a.k₁) → PipeStmt a b
  | some x => .pop (.inl a.k₁) (fun s _ => s)
      (.push (.inr b.k₀) (fun _ => c x) (transferNext a b))
  | none => .goto fun _ => .inr (.inr b.main)

/-- Run the first machine, move its output onto the second machine's input stack,
and run the second machine. Convert each transferred symbol with the supplied map. -/
def pipe (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) : FinTM2 := by
  letI := a.kFin
  letI := b.kFin
  letI := a.ΛFin
  letI := b.ΛFin
  letI := a.σFin
  letI := b.σFin
  exact
    { K := a.K ⊕ b.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := .inl a.k₀
      k₁ := .inr b.k₁
      Γ := PipeAlphabet a b
      Λ := PipeLabel a b
      main := .inl a.main
      ΛFin := inferInstance
      σ := PipeState a b
      initialState := (a.initialState, b.initialState, none)
      σFin := inferInstance
      Γk₀Fin := a.Γk₀Fin
      m := fun
        | .inl l => liftLeft a b (a.m l)
        | .inr (.inl x) => transfer a b c x
        | .inr (.inr l) => liftRight a b (b.m l) }

/-- If both original machines have finite alphabets on every stack,
the composed machine has finite alphabets on every stack. -/
def pipe_stackFintype (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀)
    (fa : ∀ k, Fintype (a.Γ k)) (fb : ∀ k, Fintype (b.Γ k)) :
    ∀ k : (pipe a b c).K, Fintype ((pipe a b c).Γ k)
  | .inl k => fa k
  | .inr k => fb k

private abbrev Stacks (a : FinTM2) := ∀ k, List (a.Γ k)

private def joinStacks (a b : FinTM2) (sa : Stacks a) (sb : Stacks b) :
    ∀ k, List (PipeAlphabet a b k)
  | .inl k => sa k
  | .inr k => sb k

@[simp] private theorem joinStacks_update_left (a b : FinTM2) (sa : Stacks a)
    (sb : Stacks b) (k : a.K) (xs : List (a.Γ k)) :
    update (joinStacks a b sa sb) (Sum.inl k) xs = joinStacks a b (update sa k xs) sb := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [joinStacks]
    · rw [update_noteq (fun he => h (Sum.inl.inj he))]
      simp [joinStacks, update_noteq h]
  | inr j => simp [joinStacks, update_noteq]

@[simp] private theorem joinStacks_update_right (a b : FinTM2) (sa : Stacks a)
    (sb : Stacks b) (k : b.K) (xs : List (b.Γ k)) :
    update (joinStacks a b sa sb) (Sum.inr k) xs = joinStacks a b sa (update sb k xs) := by
  funext j
  cases j with
  | inl j => simp [joinStacks, update_noteq]
  | inr j =>
    by_cases h : j = k
    · subst j
      simp [joinStacks]
    · rw [update_noteq (fun he => h (Sum.inr.inj he))]
      simp [joinStacks, update_noteq h]

private def singleStack (a : FinTM2) (k : a.K) (xs : List (a.Γ k)) : Stacks a :=
  update (fun _ => []) k xs

private theorem joinStacks_single_left (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (k : a.K) (xs : List (a.Γ k)) :
    joinStacks a b (singleStack a k xs) (fun _ => []) =
    singleStack (pipe a b c) (.inl k) xs := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [joinStacks, singleStack]
    · have h' : (Sum.inl j : (pipe a b c).K) ≠ Sum.inl k := fun he => h (Sum.inl.inj he)
      simp only [joinStacks, singleStack, update_noteq h]
      exact (update_noteq (β := fun t => List (PipeAlphabet a b t)) h' xs (fun _ => [])).symm
  | inr j => simp [joinStacks, singleStack, update_noteq]

private theorem joinStacks_single_right (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (k : b.K) (xs : List (b.Γ k)) :
    joinStacks a b (fun _ => []) (singleStack b k xs) =
    singleStack (pipe a b c) (.inr k) xs := by
  funext j
  cases j with
  | inl j => simp [joinStacks, singleStack, update_noteq]
  | inr j =>
    by_cases h : j = k
    · subst j
      simp [joinStacks, singleStack]
    · have h' : (Sum.inr j : (pipe a b c).K) ≠ Sum.inr k := fun he => h (Sum.inr.inj he)
      simp only [joinStacks, singleStack, update_noteq h]
      exact (update_noteq (β := fun t => List (PipeAlphabet a b t)) h' xs (fun _ => [])).symm

private theorem initList_stk (a : FinTM2) (xs : List (a.Γ a.k₀)) :
    (initList a xs).stk = singleStack a a.k₀ xs := by
  funext j
  by_cases h : j = a.k₀
  · subst j
    simp [initList, singleStack]
  · simp [initList, singleStack, h, update_noteq]

private theorem haltList_stk (a : FinTM2) (xs : List (a.Γ a.k₁)) :
    (haltList a xs).stk = singleStack a a.k₁ xs := by
  funext j
  by_cases h : j = a.k₁
  · subst j
    simp [haltList, singleStack]
  · simp [haltList, singleStack, h, update_noteq]

private def transferCfg (a b : FinTM2) (v : a.σ) (sa : Stacks a)
    (sb : Stacks b) : PipeCfg a b :=
  let head := (sa a.k₁).head?
  ⟨some (.inr (.inl head)), (v, b.initialState, head), joinStacks a b sa sb⟩

private def leftCfg (a b : FinTM2) (p : a.Cfg) : PipeCfg a b :=
  match p.l with
  | some l => ⟨some (.inl l), (p.var, b.initialState, none),
      joinStacks a b p.stk (fun _ => [])⟩
  | none => transferCfg a b p.var p.stk (fun _ => [])

private def rightCfg (a b : FinTM2) (p : b.Cfg) : PipeCfg a b :=
  ⟨p.l.map (fun l => .inr (.inr l)), (a.initialState, p.var, none),
    joinStacks a b (fun _ => []) p.stk⟩

private theorem liftLeft_stepAux (a b : FinTM2) (q : a.Stmt) (v : a.σ)
    (s : Stacks a) :
    TM2.stepAux (liftLeft a b q) (v, b.initialState, none) (joinStacks a b s (fun _ => [])) =
      leftCfg a b (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa [liftLeft, joinStacks] using ih v (update s k (f v :: s k))
  | peek k f _ ih => exact ih (f v (s k).head?) s
  | pop k f q ih =>
    simpa [liftLeft, joinStacks] using ih (f v (s k).head?) (update s k (s k).tail)
  | load f _ ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases h : f v <;> simp [liftLeft, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

private theorem liftRight_stepAux (a b : FinTM2) (q : b.Stmt) (v : b.σ)
    (s : Stacks b) :
    TM2.stepAux (liftRight a b q) (a.initialState, v, none) (joinStacks a b (fun _ => []) s) =
      rightCfg a b (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa [liftRight, joinStacks] using ih v (update s k (f v :: s k))
  | peek k f _ ih => exact ih (f v (s k).head?) s
  | pop k f q ih =>
    simpa [liftRight, joinStacks] using ih (f v (s k).head?) (update s k (s k).tail)
  | load f _ ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases h : f v <;> simp [liftRight, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

private theorem liftLeft_step (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) {p q : a.Cfg} (h : a.step p = some q) :
    (pipe a b c).step (leftCfg a b p) = some (leftCfg a b q) := by
  rcases p with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (a.m l) v s) = some q at h
    cases h
    exact congrArg some (liftLeft_stepAux a b (a.m l) v s)

private theorem liftRight_step (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) {p q : b.Cfg} (h : b.step p = some q) :
    (pipe a b c).step (rightCfg a b p) = some (rightCfg a b q) := by
  rcases p with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (b.m l) v s) = some q at h
    cases h
    exact congrArg some (liftRight_stepAux a b (b.m l) v s)

private theorem iterate_some {α β : Type} {f : α → Option α} {g : β → Option β}
    (lift : α → β) (step : ∀ {p q}, f p = some q → g (lift p) = some (lift q))
    {n : ℕ} {p q : α} (run : (flip bind f)^[n] (some p) = some q) :
    (flip bind g)^[n] (some (lift p)) = some (lift q) := by
  have none_fixed (m : ℕ) : (flip bind f)^[m] none = none := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply]; exact ih
  induction n generalizing p with
  | zero =>
    change some p = some q at run
    cases run
    rfl
  | succ n ih =>
    rw [iterate_succ_apply] at run ⊢
    change (flip bind f)^[n] (f p) = some q at run
    change (flip bind g)^[n] (g (lift p)) = some (lift q)
    cases h : f p with
    | none => rw [h, none_fixed] at run; cases run
    | some r => rw [h] at run; rw [step h]; exact ih run

@[simp] private theorem singleStack_nil (a : FinTM2) (k : a.K) :
    singleStack a k [] = fun _ => [] := by
  exact update_eq_self k (fun _ => [])

@[simp] private theorem singleStack_get (a : FinTM2) (k : a.K) (xs : List (a.Γ k)) :
    singleStack a k xs k = xs := by
  simp [singleStack]

@[simp] private theorem singleStack_update (a : FinTM2) (k : a.K)
    (xs ys : List (a.Γ k)) :
    update (singleStack a k xs) k ys = singleStack a k ys := by
  simp [singleStack, update_idem]

private theorem transfer_step (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (x : a.Γ a.k₁) (xs : List (a.Γ a.k₁))
    (acc : List (b.Γ b.k₀)) :
    (pipe a b c).step
        (transferCfg a b a.initialState (singleStack a a.k₁ (x :: xs))
          (singleStack b b.k₀ acc)) =
      some (transferCfg a b a.initialState (singleStack a a.k₁ xs)
        (singleStack b b.k₀ (c x :: acc))) := by
  rw [transferCfg, singleStack_get]
  change some (TM2.stepAux (transfer a b c (some x)) _
    (joinStacks a b (singleStack a a.k₁ (x :: xs)) (singleStack b b.k₀ acc))) = _
  simp only [transfer, TM2.stepAux, joinStacks_update_left, joinStacks_update_right,
    joinStacks, singleStack_get, singleStack_update, List.tail_cons, transferNext, transferCfg]

private theorem transfer_finish (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (acc : List (b.Γ b.k₀)) :
    (pipe a b c).step
        (transferCfg a b a.initialState (singleStack a a.k₁ []) (singleStack b b.k₀ acc)) =
      some (rightCfg a b (initList b acc)) := by
  rw [transferCfg, singleStack_get]
  change some (TM2.stepAux (transfer a b c none) _
    (joinStacks a b (singleStack a a.k₁ []) (singleStack b b.k₀ acc))) = _
  simp only [transfer, TM2.stepAux, rightCfg, initList_stk, singleStack_nil]
  rfl

private theorem transfer_run (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (xs : List (a.Γ a.k₁)) (acc : List (b.Γ b.k₀)) :
    (flip bind (pipe a b c).step)^[xs.length + 1]
        (some (transferCfg a b a.initialState (singleStack a a.k₁ xs)
          (singleStack b b.k₀ acc))) =
      some (rightCfg a b (initList b (xs.reverse.map c ++ acc))) := by
  induction xs generalizing acc with
  | nil =>
    simpa only [List.length_nil, List.reverse_nil, List.map_nil, List.nil_append] using
      transfer_finish a b c acc
  | cons x xs ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (pipe a b c).step)^[xs.length + 1]
      ((pipe a b c).step (transferCfg a b a.initialState (singleStack a a.k₁ (x :: xs))
        (singleStack b b.k₀ acc))) = _
    rw [transfer_step, ih]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem pipe_init (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (xs : List (a.Γ a.k₀)) :
    leftCfg a b (initList a xs) = initList (pipe a b c) xs := by
  change (⟨some (.inl a.main), (a.initialState, b.initialState, none),
    joinStacks a b (initList a xs).stk (fun _ => [])⟩ : (pipe a b c).Cfg) = _
  rw [initList_stk, joinStacks_single_left a b c]
  exact congrArg (fun stk => (⟨some (.inl a.main), (a.initialState, b.initialState, none), stk⟩ :
    (pipe a b c).Cfg)) (initList_stk (pipe a b c) xs).symm

private theorem pipe_halt (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) (ys : List (b.Γ b.k₁)) :
    rightCfg a b (haltList b ys) = haltList (pipe a b c) ys := by
  change (⟨none, (a.initialState, b.initialState, none),
    joinStacks a b (fun _ => []) (haltList b ys).stk⟩ : (pipe a b c).Cfg) = _
  rw [haltList_stk, joinStacks_single_right a b c]
  exact congrArg (TM2.Cfg.mk none (a.initialState, b.initialState, none))
    (haltList_stk (pipe a b c) ys).symm

/-- Composition costs one step per transferred symbol, plus one step to start the
second machine. Stacking the transferred symbols reverses their order. -/
def pipe_outputs (a b : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → b.Γ b.k₀) {xs : List (a.Γ a.k₀)} {mid : List (a.Γ a.k₁)}
    {ys : List (b.Γ b.k₁)} {u v : ℕ}
    (ha : TM2OutputsInTime a xs (some mid) u)
    (hb : TM2OutputsInTime b (mid.reverse.map c) (some ys) v) :
    TM2OutputsInTime (pipe a b c) xs (some ys) (u + mid.length + 1 + v) := by
  have first := iterate_some (leftCfg a b) (liftLeft_step a b c) ha.evals_in_steps
  have second := iterate_some (rightCfg a b) (liftRight_step a b c) hb.evals_in_steps
  have bridge := transfer_run a b c mid []
  rw [pipe_init a b c] at first
  rw [pipe_halt a b c] at second
  simp only [List.append_nil, singleStack_nil] at bridge
  change (flip bind (pipe a b c).step)^[ha.steps]
      (some (initList (pipe a b c) xs)) =
    some (transferCfg a b a.initialState (haltList a mid).stk (fun _ => [])) at first
  rw [haltList_stk] at first
  refine ⟨⟨hb.steps + (mid.length + 1) + ha.steps, ?_⟩, ?_⟩
  · rw [iterate_add_apply, first, iterate_add_apply, bridge, second]
    rfl
  · have bound := Nat.add_le_add (Nat.add_le_add hb.steps_le_m (le_refl (mid.length + 1)))
      ha.steps_le_m
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound

#print axioms pipe
#print axioms pipe_stackFintype
#print axioms pipe_outputs

end Andreev.Bit
