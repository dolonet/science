import MachinePipe

namespace Andreev.Bit

open Turing Function

private abbrev LoopKey (a : FinTM2) := (Bool × a.K) ⊕ Unit

private abbrev loopWork {a : FinTM2} (side : Bool) (k : a.K) : LoopKey a :=
  .inl (side, k)

private abbrev loopOut (a : FinTM2) : LoopKey a := .inr ()

private abbrev LoopAlphabet (a : FinTM2) : LoopKey a → Type
  | .inl (_, k) => a.Γ k
  | .inr _ => a.Γ a.k₀

private abbrev LoopLabel (a : FinTM2) :=
  Bool × (Unit ⊕ (a.Λ ⊕ (Option (a.Γ a.k₁) ⊕ Option (a.Γ a.k₀))))

private abbrev checkLabel (a : FinTM2) (side : Bool) : LoopLabel a :=
  (side, .inl ())

private abbrev bodyLabel (a : FinTM2) (side : Bool) (l : a.Λ) : LoopLabel a :=
  (side, .inr (.inl l))

private abbrev moveLabel (a : FinTM2) (side : Bool) (x : Option (a.Γ a.k₁)) : LoopLabel a :=
  (side, .inr (.inr (.inl x)))

private abbrev finishLabel (a : FinTM2) (side : Bool) (x : Option (a.Γ a.k₀)) : LoopLabel a :=
  (side, .inr (.inr (.inr x)))

private abbrev LoopState (a : FinTM2) :=
  a.σ × Option (a.Γ a.k₁) × Option (a.Γ a.k₀)

private abbrev baseState (a : FinTM2) : LoopState a := (a.initialState, none, none)

private abbrev LoopStmt (a : FinTM2) :=
  TM2.Stmt (LoopAlphabet a) (LoopLabel a) (LoopState a)

private abbrev LoopCfg (a : FinTM2) :=
  TM2.Cfg (LoopAlphabet a) (LoopLabel a) (LoopState a)

private abbrev putMove (a : FinTM2) (v : LoopState a) (x : Option (a.Γ a.k₁)) :
    LoopState a :=
  (v.1, x, none)

private abbrev putFinish (a : FinTM2) (v : LoopState a) (x : Option (a.Γ a.k₀)) :
    LoopState a :=
  (v.1, none, x)

private def moveNext (a : FinTM2) (side : Bool) : LoopStmt a :=
  .peek (loopWork side a.k₁) (putMove a) (.goto fun v => moveLabel a side v.2.1)

private def finishNext (a : FinTM2) (side : Bool) : LoopStmt a :=
  .peek (loopWork side a.k₀) (putFinish a) (.goto fun v => finishLabel a side v.2.2)

private def checkStmt (a : FinTM2) (side : Bool) (more : a.Γ a.k₀ → Bool) : LoopStmt a :=
  .pop (loopWork side a.k₀) (putFinish a)
    (.branch (fun v => (v.2.2.map more).getD false)
      (.load (fun _ => baseState a) (.goto fun _ => bodyLabel a side a.main))
      (finishNext a side))

private def liftBody (a : FinTM2) (side : Bool) : a.Stmt → LoopStmt a
  | .push k f q => .push (loopWork side k) (fun v => f v.1) (liftBody a side q)
  | .peek k f q => .peek (loopWork side k) (fun v x => (f v.1 x, v.2)) (liftBody a side q)
  | .pop k f q => .pop (loopWork side k) (fun v x => (f v.1 x, v.2)) (liftBody a side q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftBody a side q)
  | .branch f q r => .branch (fun v => f v.1) (liftBody a side q) (liftBody a side r)
  | .goto f => .goto fun v => bodyLabel a side (f v.1)
  | .halt => moveNext a side

private def moveStmt (a : FinTM2) (side : Bool) (c : a.Γ a.k₁ → a.Γ a.k₀) :
    Option (a.Γ a.k₁) → LoopStmt a
  | some x => .pop (loopWork side a.k₁) (fun v _ => v)
      (.push (loopWork (!side) a.k₀) (fun _ => c x) (moveNext a side))
  | none => .load (fun _ => baseState a) (.goto fun _ => checkLabel a (!side))

private def finishStmt (a : FinTM2) (side : Bool) : Option (a.Γ a.k₀) → LoopStmt a
  | some x => .pop (loopWork side a.k₀) (fun v _ => v)
      (.push (loopOut a) (fun _ => x) (finishNext a side))
  | none => .load (fun _ => baseState a) .halt

/-- Test and remove the first input symbol, then either call the body or finish.
Each body output is converted and reversed before the next test. On finishing,
the remaining symbols are reversed onto the final output stack. -/
def loop (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool) : FinTM2 := by
  letI := a.kFin
  letI := a.ΛFin
  letI := a.σFin
  letI := a.Γk₀Fin
  exact
    { K := LoopKey a
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := loopWork false a.k₀
      k₁ := loopOut a
      Γ := LoopAlphabet a
      Λ := LoopLabel a
      main := checkLabel a false
      ΛFin := inferInstance
      σ := LoopState a
      initialState := baseState a
      σFin := inferInstance
      Γk₀Fin := a.Γk₀Fin
      m := fun
        | (side, .inl _) => checkStmt a side more
        | (side, .inr (.inl l)) => liftBody a side (a.m l)
        | (side, .inr (.inr (.inl x))) => moveStmt a side c x
        | (side, .inr (.inr (.inr x))) => finishStmt a side x }

/-- All stack alphabets remain finite when every stack alphabet of the body is finite. -/
def loop_stackFintype (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (fa : ∀ k, Fintype (a.Γ k)) :
    ∀ k : (loop a c more).K, Fintype ((loop a c more).Γ k)
  | .inl (_, k) => fa k
  | .inr _ => a.Γk₀Fin

/-- A terminating loop run with its time budget. A body call is charged its own
budget, one step for each transferred output symbol, and two control steps. -/
inductive LoopRun (a : FinTM2) (c : a.Γ a.k₁ → a.Γ a.k₀)
    (more : a.Γ a.k₀ → Bool) : List (a.Γ a.k₀) → List (a.Γ a.k₀) → ℕ → Type
  | empty : LoopRun a c more [] [] 2
  | stop {x xs} : more x = false → LoopRun a c more (x :: xs) xs.reverse (xs.length + 2)
  | next {x xs mid ys u v} :
      more x = true → TM2OutputsInTime a xs (some mid) u →
      LoopRun a c more (mid.reverse.map c) ys v →
      LoopRun a c more (x :: xs) ys (u + mid.length + 2 + v)

private abbrev Stacks (a : FinTM2) := ∀ k, List (a.Γ k)

private def singleStack (a : FinTM2) (k : a.K) (xs : List (a.Γ k)) : Stacks a :=
  update (fun _ => []) k xs

@[simp] private theorem singleStack_nil (a : FinTM2) (k : a.K) :
    singleStack a k [] = fun _ => [] := by
  exact update_eq_self k (fun _ => [])

@[simp] private theorem singleStack_get (a : FinTM2) (k : a.K) (xs : List (a.Γ k)) :
    singleStack a k xs k = xs := by
  simp [singleStack]

@[simp] private theorem singleStack_update (a : FinTM2) (k : a.K) (xs ys : List (a.Γ k)) :
    update (singleStack a k xs) k ys = singleStack a k ys := by
  simp [singleStack, update_idem]

private theorem initList_stk (a : FinTM2) (xs : List (a.Γ a.k₀)) :
    (initList a xs).stk = singleStack a a.k₀ xs := by
  funext k
  by_cases h : k = a.k₀
  · subst k
    simp [initList, singleStack]
  · simp [initList, singleStack, h, update_noteq]

private theorem haltList_stk (a : FinTM2) (xs : List (a.Γ a.k₁)) :
    (haltList a xs).stk = singleStack a a.k₁ xs := by
  funext k
  by_cases h : k = a.k₁
  · subst k
    simp [haltList, singleStack]
  · simp [haltList, singleStack, h, update_noteq]

private def loopStacks (a : FinTM2) (side : Bool) (live waiting : Stacks a)
    (out : List (a.Γ a.k₀)) : ∀ k, List (LoopAlphabet a k)
  | .inl (s, k) => if s = side then live k else waiting k
  | .inr _ => out

@[simp] private theorem loopStacks_work (a : FinTM2) (side : Bool) (live waiting : Stacks a)
    (out : List (a.Γ a.k₀)) (k : a.K) :
    loopStacks a side live waiting out (loopWork side k) = live k := by
  simp [loopStacks]

@[simp] private theorem loopStacks_wait (a : FinTM2) (side : Bool) (live waiting : Stacks a)
    (out : List (a.Γ a.k₀)) (k : a.K) :
    loopStacks a side live waiting out (loopWork (!side) k) = waiting k := by
  cases side <;> rfl

@[simp] private theorem loopStacks_out (a : FinTM2) (side : Bool) (live waiting : Stacks a)
    (out : List (a.Γ a.k₀)) :
    loopStacks a side live waiting out (loopOut a) = out := rfl

private theorem loopStacks_swap (a : FinTM2) (side : Bool) (live waiting : Stacks a)
    (out : List (a.Γ a.k₀)) :
    loopStacks a side live waiting out = loopStacks a (!side) waiting live out := by
  funext j
  rcases j with ⟨s, k⟩ | ⟨⟩
  · cases s <;> cases side <;> rfl
  · rfl

@[simp] private theorem loopStacks_update_work (a : FinTM2) (side : Bool)
    (live waiting : Stacks a) (out : List (a.Γ a.k₀)) (k : a.K) (xs : List (a.Γ k)) :
    update (loopStacks a side live waiting out) (loopWork side k) xs =
      loopStacks a side (update live k xs) waiting out := by
  funext j
  rcases j with ⟨s, j⟩ | ⟨⟩
  · by_cases hs : s = side
    · subst s
      by_cases hj : j = k
      · subst j
        simp
      · have h : (loopWork side j : LoopKey a) ≠ loopWork side k := by simpa using hj
        rw [update_noteq h]
        simp [update_noteq hj]
    · have h : (loopWork s j : LoopKey a) ≠ loopWork side k := by
        intro he
        exact hs (congrArg Prod.fst (Sum.inl.inj he))
      rw [update_noteq h]
      simp [loopStacks, hs]
  · simp [loopStacks, update_noteq]

@[simp] private theorem loopStacks_update_wait (a : FinTM2) (side : Bool)
    (live waiting : Stacks a) (out : List (a.Γ a.k₀)) (k : a.K) (xs : List (a.Γ k)) :
    update (loopStacks a side live waiting out) (loopWork (!side) k) xs =
      loopStacks a side live (update waiting k xs) out := by
  calc
    _ = update (loopStacks a (!side) waiting live out) (loopWork (!side) k) xs :=
      congrArg (fun s => update s (loopWork (!side) k) xs) (loopStacks_swap a side live waiting out)
    _ = loopStacks a (!side) (update waiting k xs) live out := loopStacks_update_work ..
    _ = loopStacks a side live (update waiting k xs) out := by
      simpa only [Bool.not_not] using loopStacks_swap a (!side) (update waiting k xs) live out

@[simp] private theorem loopStacks_update_out (a : FinTM2) (side : Bool)
    (live waiting : Stacks a) (out ys : List (a.Γ a.k₀)) :
    update (loopStacks a side live waiting out) (loopOut a) ys =
      loopStacks a side live waiting ys := by
  funext j
  rcases j with ⟨s, j⟩ | ⟨⟩
  · simp [loopStacks, update_noteq]
  · simp [loopStacks]

private def checkCfg (a : FinTM2) (side : Bool) (xs : List (a.Γ a.k₀)) : LoopCfg a :=
  ⟨some (checkLabel a side), baseState a,
    loopStacks a side (singleStack a a.k₀ xs) (fun _ => []) []⟩

private def moveCfg (a : FinTM2) (side : Bool) (v : a.σ) (s waiting : Stacks a) :
    LoopCfg a :=
  let x := (s a.k₁).head?
  ⟨some (moveLabel a side x), (v, x, none), loopStacks a side s waiting []⟩

private def bodyCfg (a : FinTM2) (side : Bool) (cfg : a.Cfg) : LoopCfg a :=
  match cfg.l with
  | some l => ⟨some (bodyLabel a side l), (cfg.var, none, none),
      loopStacks a side cfg.stk (fun _ => []) []⟩
  | none => moveCfg a side cfg.var cfg.stk (fun _ => [])

private def finishCfg (a : FinTM2) (side : Bool) (xs out : List (a.Γ a.k₀)) : LoopCfg a :=
  let x := xs.head?
  ⟨some (finishLabel a side x), (a.initialState, none, x),
    loopStacks a side (singleStack a a.k₀ xs) (fun _ => []) out⟩

private def doneCfg (a : FinTM2) (out : List (a.Γ a.k₀)) : LoopCfg a :=
  ⟨none, baseState a, fun
    | .inl _ => []
    | .inr _ => out⟩

private theorem loopStacks_empty (a : FinTM2) (side : Bool) (out : List (a.Γ a.k₀)) :
    loopStacks a side (fun _ => []) (fun _ => []) out = (doneCfg a out).stk := by
  funext k
  rcases k with ⟨s, k⟩ | ⟨⟩
  · simp [loopStacks, doneCfg]
  · rfl

private theorem liftBody_stepAux (a : FinTM2) (side : Bool) (q : a.Stmt)
    (v : a.σ) (s : Stacks a) :
    TM2.stepAux (liftBody a side q) (v, none, none) (loopStacks a side s (fun _ => []) []) =
      bodyCfg a side (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa [liftBody] using ih v (update s k (f v :: s k))
  | peek k f q ih => simpa [liftBody] using ih (f v (s k).head?) s
  | pop k f q ih =>
    simpa [liftBody] using ih (f v (s k).head?) (update s k (s k).tail)
  | load f _ ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases h : f v <;> simp [liftBody, h, ihq, ihr]
  | goto f => rfl
  | halt => simp [liftBody, moveNext, bodyCfg, moveCfg]

private theorem liftBody_step (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) {p q : a.Cfg} (h : a.step p = some q) :
    (loop a c more).step (bodyCfg a side p) = some (bodyCfg a side q) := by
  rcases p with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (a.m l) v s) = some q at h
    cases h
    exact congrArg some (liftBody_stepAux a side (a.m l) v s)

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

private theorem check_continue (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (x : a.Γ a.k₀) (xs : List (a.Γ a.k₀)) (h : more x = true) :
    (loop a c more).step (checkCfg a side (x :: xs)) =
      some (bodyCfg a side (initList a xs)) := by
  change some (TM2.stepAux (checkStmt a side more) (baseState a)
    (loopStacks a side (singleStack a a.k₀ (x :: xs)) (fun _ => []) [])) = _
  rw [show bodyCfg a side (initList a xs) = ⟨some (bodyLabel a side a.main),
      baseState a, loopStacks a side (initList a xs).stk (fun _ => []) []⟩ from rfl, initList_stk]
  simp [checkStmt, h]

private theorem check_stop (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (xs : List (a.Γ a.k₀)) (h : (xs.head?.map more).getD false = false) :
    (loop a c more).step (checkCfg a side xs) =
      some (finishCfg a side xs.tail []) := by
  change some (TM2.stepAux (checkStmt a side more) (baseState a)
    (loopStacks a side (singleStack a a.k₀ xs) (fun _ => []) [])) = _
  simp [checkStmt, h, finishNext, finishCfg]

private theorem move_step (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (x : a.Γ a.k₁) (xs : List (a.Γ a.k₁)) (acc : List (a.Γ a.k₀)) :
    (loop a c more).step (moveCfg a side a.initialState (singleStack a a.k₁ (x :: xs))
      (singleStack a a.k₀ acc)) =
      some (moveCfg a side a.initialState (singleStack a a.k₁ xs)
        (singleStack a a.k₀ (c x :: acc))) := by
  rw [moveCfg, singleStack_get]
  change some (TM2.stepAux (moveStmt a side c (some x)) _
    (loopStacks a side (singleStack a a.k₁ (x :: xs)) (singleStack a a.k₀ acc) [])) = _
  simp [moveStmt, moveNext, moveCfg]

private theorem move_done (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool) (side : Bool)
    (acc : List (a.Γ a.k₀)) :
    (loop a c more).step (moveCfg a side a.initialState (singleStack a a.k₁ [])
      (singleStack a a.k₀ acc)) =
      some (checkCfg a (!side) acc) := by
  rw [moveCfg, singleStack_get]
  change some (TM2.stepAux (moveStmt a side c none) _
    (loopStacks a side (singleStack a a.k₁ []) (singleStack a a.k₀ acc) [])) = _
  simp only [moveStmt, TM2.stepAux, checkCfg, singleStack_nil]
  rw [loopStacks_swap a side]

private theorem finish_step (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (x : a.Γ a.k₀) (xs acc : List (a.Γ a.k₀)) :
    (loop a c more).step (finishCfg a side (x :: xs) acc) =
      some (finishCfg a side xs (x :: acc)) := by
  change some (TM2.stepAux (finishStmt a side (some x)) _
    (loopStacks a side (singleStack a a.k₀ (x :: xs)) (fun _ => []) acc)) = _
  simp [finishStmt, finishNext, finishCfg]

private theorem finish_done (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (acc : List (a.Γ a.k₀)) :
    (loop a c more).step (finishCfg a side [] acc) = some (doneCfg a acc) := by
  change some (TM2.stepAux (finishStmt a side none) _
    (loopStacks a side (singleStack a a.k₀ []) (fun _ => []) acc)) = _
  simp only [finishStmt, TM2.stepAux, singleStack_nil, loopStacks_empty]
  rfl

private abbrev RunsTo (tm : FinTM2) (p q : tm.Cfg) (t : ℕ) :=
  EvalsToInTime tm.step p (some q) t

private def oneStep {tm : FinTM2} {p q : tm.Cfg} (h : tm.step p = some q) :
    RunsTo tm p q 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def linkRuns {tm : FinTM2} {p q r : tm.Cfg} {u v : ℕ}
    (first : RunsTo tm p q u) (second : RunsTo tm q r v) :
    RunsTo tm p r (u + v) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def move_run (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (xs : List (a.Γ a.k₁)) (acc : List (a.Γ a.k₀)) :
    RunsTo (loop a c more)
      (moveCfg a side a.initialState (singleStack a a.k₁ xs) (singleStack a a.k₀ acc))
      (checkCfg a (!side) (xs.reverse.map c ++ acc)) (xs.length + 1) := by
  induction xs generalizing acc with
  | nil => simpa only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil] using
      oneStep (tm := loop a c more) (move_done a c more side acc)
  | cons x xs ih =>
    simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      linkRuns (tm := loop a c more) (oneStep (move_step a c more side x xs acc)) (ih (c x :: acc))

private def finish_run (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) (xs acc : List (a.Γ a.k₀)) :
    RunsTo (loop a c more) (finishCfg a side xs acc) (doneCfg a (xs.reverse ++ acc))
      (xs.length + 1) := by
  induction xs generalizing acc with
  | nil => simpa only [List.reverse_nil, List.nil_append, List.length_nil] using
      oneStep (tm := loop a c more) (finish_done a c more side acc)
  | cons x xs ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      linkRuns (tm := loop a c more) (oneStep (finish_step a c more side x xs acc)) (ih (x :: acc))

private def body_run (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    (side : Bool) {xs : List (a.Γ a.k₀)} {mid : List (a.Γ a.k₁)} {u : ℕ}
    (ha : TM2OutputsInTime a xs (some mid) u) :
    RunsTo (loop a c more) (bodyCfg a side (initList a xs))
      (moveCfg a side a.initialState (singleStack a a.k₁ mid) (fun _ => [])) u := by
  refine ⟨⟨ha.steps, ?_⟩, ha.steps_le_m⟩
  have reached := iterate_some (bodyCfg a side) (liftBody_step a c more side) ha.evals_in_steps
  change _ = some (bodyCfg a side (haltList a mid)) at reached
  have halted : bodyCfg a side (haltList a mid) =
      moveCfg a side a.initialState (singleStack a a.k₁ mid) (fun _ => []) := by
    change moveCfg a side a.initialState (haltList a mid).stk (fun _ => []) = _
    rw [haltList_stk]
  simpa only [halted] using reached

private def loop_run (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    {xs ys : List (a.Γ a.k₀)} {t : ℕ} (run : LoopRun a c more xs ys t) (side : Bool) :
    RunsTo (loop a c more) (checkCfg a side xs) (doneCfg a ys) t :=
  match run with
  | .empty =>
    linkRuns (oneStep (check_stop a c more side [] rfl)) (finish_run a c more side [] [])
  | @LoopRun.stop _ _ _ x xs h => by
    have first := oneStep (tm := loop a c more) (check_stop a c more side (x :: xs) (by simpa using h))
    have execution := linkRuns first (finish_run a c more side xs [])
    simpa only [List.reverse_append, List.append_nil, List.tail_cons,
      show 1 + (xs.length + 1) = xs.length + 2 by omega] using execution
  | @LoopRun.next _ _ _ x xs mid ys u v h ha tail => by
    have first := oneStep (tm := loop a c more) (check_continue a c more side x xs h)
    have body := body_run a c more side ha
    have move := move_run a c more side mid []
    simp only [singleStack_nil, List.append_nil] at move
    have rest := loop_run a c more tail (!side)
    have execution := linkRuns (linkRuns first body) (linkRuns move rest)
    simpa only [show 1 + u + (mid.length + 1 + v) = u + mid.length + 2 + v by omega]
      using execution

private theorem loop_init (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool) (xs : List (a.Γ a.k₀)) :
    checkCfg a false xs = initList (loop a c more) xs := by
  have stacks : (checkCfg a false xs).stk = (initList (loop a c more) xs).stk := by
    rw [initList_stk]
    funext j
    rcases j with ⟨side, k⟩ | ⟨⟩
    · cases side
      · by_cases h : k = a.k₀
        · subst k
          simp [checkCfg, singleStack, loop]
        · have ne : (loopWork false k : LoopKey a) ≠ loopWork false a.k₀ := by simpa using h
          rw [show (Sum.inl (false, k) : LoopKey a) = loopWork false k from rfl]
          simp [checkCfg, singleStack, update_noteq h, update_noteq ne, loop]
      · have ne : (loopWork true k : LoopKey a) ≠ loopWork false a.k₀ := by simp
        rw [show (Sum.inl (true, k) : LoopKey a) = loopWork true k from rfl]
        simp [checkCfg, loopStacks, singleStack, update_noteq ne, loop]
    · simp [checkCfg, loopStacks, singleStack, update_noteq, loop]
  exact congrArg (TM2.Cfg.mk (some (checkLabel a false)) (baseState a)) stacks

private theorem loop_halt (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool) (ys : List (a.Γ a.k₀)) :
    doneCfg a ys = haltList (loop a c more) ys := by
  have stacks : (doneCfg a ys).stk = (haltList (loop a c more) ys).stk := by
    rw [haltList_stk]
    funext j
    rcases j with ⟨side, k⟩ | j
    · simp [doneCfg, singleStack, update_noteq, loop]
    · cases j
      simp [doneCfg, singleStack, loop]
  exact congrArg (TM2.Cfg.mk none (baseState a)) stacks

/-- A terminating run witnesses the output of the loop machine within its budget. -/
def loop_outputs (a : FinTM2) [Fintype (a.Γ a.k₁)]
    (c : a.Γ a.k₁ → a.Γ a.k₀) (more : a.Γ a.k₀ → Bool)
    {xs ys : List (a.Γ a.k₀)} {t : ℕ} (run : LoopRun a c more xs ys t) :
    TM2OutputsInTime (loop a c more) xs (some ys) t := by
  have execution := loop_run a c more run false
  change EvalsToInTime (loop a c more).step (checkCfg a false xs) (some (doneCfg a ys)) t at execution
  rw [loop_init a c more, loop_halt a c more] at execution
  exact execution

#print axioms loop
#print axioms loop_stackFintype
#print axioms LoopRun
#print axioms loop_outputs

end Andreev.Bit
