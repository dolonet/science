import WordTime
import Mathlib.Computability.TMComputable

namespace Andreev.Bit

open Turing Function Polynomial

private inductive Extra
  | input | pending | context | bodyForward | contextForward | output
  deriving DecidableEq

private instance : Fintype Extra :=
  Fintype.ofList [.input, .pending, .context, .bodyForward, .contextForward, .output]
    (by intro k; cases k <;> simp)

private abbrev Source (a : FinTM2) (C : Type) := a.Γ a.k₀ ⊕ C
private abbrev Target (a : FinTM2) (C : Type) := a.Γ a.k₁ ⊕ C

private abbrev FrameAlphabet (a : FinTM2) (C : Type) : a.K ⊕ Extra → Type
  | .inl k => a.Γ k
  | .inr .input => Source a C
  | .inr .pending => a.Γ a.k₀
  | .inr .context => C
  | .inr .bodyForward => a.Γ a.k₁
  | .inr .contextForward => C
  | .inr .output => Target a C

-- The local register holds the label computed by the most recent peek.
private abbrev Label (a : FinTM2) (C : Type) :=
  a.Λ ⊕ (Unit ⊕ (Option (Source a C) ⊕ (Option (a.Γ a.k₀) ⊕
    (Option (a.Γ a.k₁) ⊕ (Option (a.Γ a.k₁) ⊕ (Option C ⊕ Option C))))))

private abbrev State (a : FinTM2) (C : Type) := a.σ × Label a C
private abbrev Stmt (a : FinTM2) (C : Type) :=
  TM2.Stmt (FrameAlphabet a C) (Label a C) (State a C)
private abbrev Cfg (a : FinTM2) (C : Type) :=
  TM2.Cfg (FrameAlphabet a C) (Label a C) (State a C)
private abbrev Stacks (a : FinTM2) (C : Type) := ∀ k, List (FrameAlphabet a C k)

variable {a : FinTM2} {C : Type}

private abbrev start : Label a C := .inr (.inl ())
private abbrev scanLabel (x : Option (Source a C)) : Label a C := .inr (.inr (.inl x))
private abbrev feedLabel (x : Option (a.Γ a.k₀)) : Label a C := .inr (.inr (.inr (.inl x)))
private abbrev bodyRevLabel (x : Option (a.Γ a.k₁)) : Label a C :=
  .inr (.inr (.inr (.inr (.inl x))))
private abbrev bodyOutLabel (x : Option (a.Γ a.k₁)) : Label a C :=
  .inr (.inr (.inr (.inr (.inr (.inl x)))))
private abbrev ctxRevLabel (x : Option C) : Label a C :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
private abbrev ctxOutLabel (x : Option C) : Label a C :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))

private def look (k : a.K ⊕ Extra) (l : Option (FrameAlphabet a C k) → Label a C) :
    Stmt a C :=
  .peek k (fun v x => (v.1, l x)) (.goto Prod.snd)

private def lookCfg (k : a.K ⊕ Extra)
    (l : Option (FrameAlphabet a C k) → Label a C) (v : a.σ) (s : Stacks a C) :
    Cfg a C :=
  let next := l (s k).head?
  ⟨some next, (v, next), s⟩

private def popPush (src dst : a.K ⊕ Extra) (x : FrameAlphabet a C dst)
    (next : Stmt a C) : Stmt a C :=
  .pop src (fun v _ => v) (.push dst (fun _ => x) next)

private def move (src dst : a.K ⊕ Extra)
    (c : FrameAlphabet a C src → FrameAlphabet a C dst)
    (l : Option (FrameAlphabet a C src) → Label a C) (done : Stmt a C) :
    Option (FrameAlphabet a C src) → Stmt a C
  | some x => popPush src dst (c x) (look src l)
  | none => done

-- Scanning reverses each input subsequence on its own stack. Feeding the body
-- reverses the pending subsequence again, leaving the context stack untouched.
private def scan : Option (Source a C) → Stmt a C
  | some (Sum.inl x) => popPush (.inr .input) (.inr .pending) x (look (.inr .input) scanLabel)
  | some (Sum.inr x) => popPush (.inr .input) (.inr .context) x (look (.inr .input) scanLabel)
  | none => look (.inr .pending) feedLabel

private def enterBody (a : FinTM2) (C : Type) : Stmt a C :=
  .load (fun _ => (a.initialState, start)) (.goto fun _ => .inl a.main)

private def finish : Stmt a C :=
  .load (fun _ => (a.initialState, start)) .halt

private def liftBody : a.Stmt → Stmt a C
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftBody q)
  | .peek k f q => .peek (.inl k) (fun v x => (f v.1 x, v.2)) (liftBody q)
  | .pop k f q => .pop (.inl k) (fun v x => (f v.1 x, v.2)) (liftBody q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftBody q)
  | .branch f q r => .branch (fun v => f v.1) (liftBody q) (liftBody r)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => look (.inl a.k₁) bodyRevLabel

-- After the body halts, two transfers preserve its physical output order.
-- The two context transfers prepend the reversed context to that same stack,
-- so reading the final stack in reverse gives the body result followed by the context.
private def program : Label a C → Stmt a C
  | .inl l => liftBody (a.m l)
  | .inr (.inl _) => look (.inr .input) scanLabel
  | .inr (.inr (.inl x)) => scan x
  | .inr (.inr (.inr (.inl x))) =>
    move (.inr .pending) (.inl a.k₀) id feedLabel (enterBody a C) x
  | .inr (.inr (.inr (.inr (.inl x)))) =>
    move (.inl a.k₁) (.inr .bodyForward) id bodyRevLabel
      (look (.inr .bodyForward) bodyOutLabel) x
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) =>
    move (.inr .bodyForward) (.inr .output) Sum.inl bodyOutLabel
      (look (.inr .context) ctxRevLabel) x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) =>
    move (.inr .context) (.inr .contextForward) id ctxRevLabel
      (look (.inr .contextForward) ctxOutLabel) x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))) =>
    move (.inr .contextForward) (.inr .output) Sum.inr ctxOutLabel finish x

private def framed (a : FinTM2) (C : Type) [Fintype C] [Fintype (a.Γ a.k₁)] :
    FinTM2 := by
  letI := a.kFin
  letI := a.ΛFin
  letI := a.σFin
  letI := a.Γk₀Fin
  exact
    { K := a.K ⊕ Extra
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := .inr .input
      k₁ := .inr .output
      Γ := FrameAlphabet a C
      Λ := Label a C
      main := start
      ΛFin := inferInstance
      σ := State a C
      initialState := (a.initialState, start)
      σFin := inferInstance
      Γk₀Fin := inferInstanceAs (Fintype (Source a C))
      m := program }

private def framedFintype (a : FinTM2) (C : Type) [Fintype C] [Fintype (a.Γ a.k₁)]
    (fa : ∀ k, Fintype (a.Γ k)) : ∀ k : (framed a C).K, Fintype ((framed a C).Γ k)
  | .inl k => fa k
  | .inr .input => by
    letI := fa a.k₀
    exact inferInstanceAs (Fintype (Source a C))
  | .inr .pending => fa a.k₀
  | .inr .context => inferInstanceAs (Fintype C)
  | .inr .bodyForward => fa a.k₁
  | .inr .contextForward => inferInstanceAs (Fintype C)
  | .inr .output => inferInstanceAs (Fintype (Target a C))

private theorem look_stepAux (k : a.K ⊕ Extra)
    (l : Option (FrameAlphabet a C k) → Label a C) (v : State a C) (s : Stacks a C) :
    TM2.stepAux (look k l) v s = lookCfg k l v.1 s := rfl

private structure ExtraStacks (a : FinTM2) (C : Type) where
  input : List (Source a C) := []
  pending : List (a.Γ a.k₀) := []
  context : List C := []
  bodyForward : List (a.Γ a.k₁) := []
  contextForward : List C := []
  output : List (Target a C) := []

private def ExtraStacks.get (e : ExtraStacks a C) :
    ∀ k : Extra, List (FrameAlphabet a C (.inr k))
  | .input => e.input
  | .pending => e.pending
  | .context => e.context
  | .bodyForward => e.bodyForward
  | .contextForward => e.contextForward
  | .output => e.output

@[simp] private theorem ExtraStacks.update_input (e : ExtraStacks a C) (xs : List (Source a C)) :
    update e.get .input xs = ({ e with input := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

@[simp] private theorem ExtraStacks.update_pending (e : ExtraStacks a C) (xs : List (a.Γ a.k₀)) :
    update e.get .pending xs = ({ e with pending := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

@[simp] private theorem ExtraStacks.update_context (e : ExtraStacks a C) (xs : List (C)) :
    update e.get .context xs = ({ e with context := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

@[simp] private theorem ExtraStacks.update_bodyForward (e : ExtraStacks a C) (xs : List (a.Γ a.k₁)) :
    update e.get .bodyForward xs = ({ e with bodyForward := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

@[simp] private theorem ExtraStacks.update_contextForward (e : ExtraStacks a C) (xs : List (C)) :
    update e.get .contextForward xs = ({ e with contextForward := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

@[simp] private theorem ExtraStacks.update_output (e : ExtraStacks a C) (xs : List (Target a C)) :
    update e.get .output xs = ({ e with output := xs } : ExtraStacks a C).get := by
  funext j
  cases j <;> simp [ExtraStacks.get, update_noteq]

private abbrev BodyStacks (a : FinTM2) := ∀ k, List (a.Γ k)

private def joined (s : BodyStacks a)
    (e : ∀ k : Extra, List (FrameAlphabet a C (.inr k))) : Stacks a C
  | .inl k => s k
  | .inr k => e k

@[simp] private theorem joined_update_body (s : BodyStacks a)
    (e : ∀ k : Extra, List (FrameAlphabet a C (.inr k)))
    (k : a.K) (xs : List (a.Γ k)) :
    update (joined s e) (.inl k) xs = joined (update s k xs) e := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [joined]
    · rw [update_noteq (fun he => h (Sum.inl.inj he))]
      simp [joined, update_noteq h]
  | inr j => simp [joined, update_noteq]

@[simp] private theorem joined_update_extra (s : BodyStacks a)
    (e : ∀ k : Extra, List (FrameAlphabet a C (.inr k)))
    (k : Extra) (xs : List (FrameAlphabet a C (.inr k))) :
    update (joined s e) (.inr k) xs = joined s (update e k xs) := by
  funext j
  cases j with
  | inl j => simp [joined, update_noteq]
  | inr j =>
    by_cases h : j = k
    · subst j
      simp [joined]
    · rw [update_noteq (fun he => h (Sum.inr.inj he))]
      simp [joined, update_noteq h]

section Run

variable [Fintype C] [Fintype (a.Γ a.k₁)]

-- A pass transfers a full stack to the top of another one in reverse order.
private theorem move_run (src dst : a.K ⊕ Extra) (h : src ≠ dst)
    (c : FrameAlphabet a C src → FrameAlphabet a C dst)
    (l : Option (FrameAlphabet a C src) → Label a C) (done : Stmt a C)
    (machine : ∀ x, (program (l x) : Stmt a C) = move src dst c l done x)
    (v : a.σ) (base : Stacks a C) (xs : List (FrameAlphabet a C src))
    (acc : List (FrameAlphabet a C dst)) :
    (flip bind (framed a C).step)^[xs.length + 1]
        (some (lookCfg src l v (update (update base src xs) dst acc))) =
      some (TM2.stepAux done (v, l none)
        (update (update base src []) dst (xs.reverse.map c ++ acc))) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, iterate_one, List.reverse_nil,
      List.map_nil, List.nil_append]
    change some (TM2.stepAux (program (l ((update (update base src []) dst acc src).head?)))
      (v, l ((update (update base src []) dst acc src).head?))
      (update (update base src []) dst acc)) = _
    simp [update_noteq h, machine, move]
  | cons x xs ih =>
    rw [List.length_cons, iterate_succ_apply]
    have step :
        (framed a C).step
          (lookCfg src l v (update (update base src (x :: xs)) dst acc)) =
        some (lookCfg src l v (update (update base src xs) dst (c x :: acc))) := by
      have head : ((update (update base src (x :: xs)) dst acc) src).head? = some x := by
        simp [update_noteq h]
      change some (TM2.stepAux (program (l _)) (v, l _)
        (update (update base src (x :: xs)) dst acc)) = _
      rw [head, machine]
      simp only [move, popPush, TM2.stepAux, update_noteq h, update_same, List.tail_cons]
      rw [update_comm (β := fun k => List (FrameAlphabet a C k)) h.symm acc xs
        (update base src (x :: xs)), update_idem]
      simp [update_idem, lookCfg, update_noteq h]
    change (flip bind (framed a C).step)^[xs.length + 1]
      ((framed a C).step (lookCfg src l v (update (update base src (x :: xs)) dst acc))) = _
    rw [step, ih]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private def scanCfg (ws : List (Source a C)) (ls : List (a.Γ a.k₀)) (cs : List C) :
    Cfg a C :=
  lookCfg (.inr .input) scanLabel a.initialState
    (joined (fun _ => []) (ExtraStacks.get {input := ws, pending := ls, context := cs}))

private theorem scan_step_left (x : a.Γ a.k₀) (ws : List (Source a C))
    (ls : List (a.Γ a.k₀)) (cs : List C) :
    (framed a C).step (scanCfg (.inl x :: ws) ls cs) = some (scanCfg ws (x :: ls) cs) := by
  let e : ExtraStacks a C := {input := .inl x :: ws, pending := ls, context := cs}
  change some (TM2.stepAux (scan (some (Sum.inl x))) _ (joined (fun _ => []) e.get)) = _
  simp only [scan, popPush, TM2.stepAux, joined_update_extra, ExtraStacks.update_input,
    ExtraStacks.update_pending]
  rfl

private theorem scan_step_right (x : C) (ws : List (Source a C))
    (ls : List (a.Γ a.k₀)) (cs : List C) :
    (framed a C).step (scanCfg (.inr x :: ws) ls cs) = some (scanCfg ws ls (x :: cs)) := by
  let e : ExtraStacks a C := {input := .inr x :: ws, pending := ls, context := cs}
  change some (TM2.stepAux (scan (some (Sum.inr x))) _ (joined (fun _ => []) e.get)) = _
  simp only [scan, popPush, TM2.stepAux, joined_update_extra, ExtraStacks.update_input,
    ExtraStacks.update_context]
  rfl

private theorem scan_run (ws : List (Source a C)) (ls : List (a.Γ a.k₀)) (cs : List C) :
    (flip bind (framed a C).step)^[ws.length + 1] (some (scanCfg ws ls cs)) =
      some (lookCfg (.inr .pending) feedLabel a.initialState
        (joined (fun _ => []) (ExtraStacks.get
          {pending := (ws.filterMap Sum.getLeft?).reverse ++ ls,
            context := (ws.filterMap Sum.getRight?).reverse ++ cs}))) := by
  induction ws generalizing ls cs with
  | nil => rfl
  | cons x ws ih =>
    rw [List.length_cons, iterate_succ_apply]
    change (flip bind (framed a C).step)^[ws.length + 1]
      ((framed a C).step (scanCfg (x :: ws) ls cs)) = _
    cases x with
    | inl x =>
      rw [scan_step_left, ih]
      simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, List.reverse_cons, List.append_assoc]
    | inr x =>
      rw [scan_step_right, ih]
      simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?, List.reverse_cons, List.append_assoc]

private def bodyCfg (e : ExtraStacks a C) (p : a.Cfg) : Cfg a C :=
  let stk := joined p.stk e.get
  match p.l with
  | some l => ⟨some (.inl l), (p.var, start), stk⟩
  | none => lookCfg (.inl a.k₁) bodyRevLabel p.var stk

private theorem liftBody_stepAux (e : ExtraStacks a C) (q : a.Stmt) (v : a.σ)
    (s : BodyStacks a) :
    TM2.stepAux (liftBody q) (v, start) (joined s e.get) = bodyCfg e (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa [liftBody, joined] using ih v (update s k (f v :: s k))
  | peek k f _ ih => exact ih (f v (s k).head?) s
  | pop k f q ih =>
    simpa [liftBody, joined] using ih (f v (s k).head?) (update s k (s k).tail)
  | load f _ ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases h : f v <;> simp [liftBody, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

private theorem liftBody_step (e : ExtraStacks a C) {p q : a.Cfg} (h : a.step p = some q) :
    (framed a C).step (bodyCfg e p) = some (bodyCfg e q) := by
  rcases p with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (a.m l) v s) = some q at h
    cases h
    exact congrArg some (liftBody_stepAux e (a.m l) v s)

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

private theorem init_stacks (m : FinTM2) (xs : List (m.Γ m.k₀)) :
    (initList m xs).stk = update (fun _ => []) m.k₀ xs := by
  funext k
  by_cases hk : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, hk, update_noteq]

private theorem halt_stacks (m : FinTM2) (xs : List (m.Γ m.k₁)) :
    (haltList m xs).stk = update (fun _ => []) m.k₁ xs := by
  funext k
  by_cases hk : k = m.k₁
  · subst k
    simp [haltList]
  · simp [haltList, hk, update_noteq]

private theorem body_init (e : ExtraStacks a C) (xs : List (a.Γ a.k₀)) :
    bodyCfg e (initList a xs) =
      ⟨some (.inl a.main), (a.initialState, start),
        joined (update (fun _ => []) a.k₀ xs) e.get⟩ := by
  change TM2.Cfg.mk (some (Sum.inl a.main)) (a.initialState, start)
      (joined (initList a xs).stk e.get) = _
  rw [init_stacks]

private theorem body_halt (e : ExtraStacks a C) (xs : List (a.Γ a.k₁)) :
    bodyCfg e (haltList a xs) =
      lookCfg (.inl a.k₁) bodyRevLabel a.initialState
        (joined (update (fun _ => []) a.k₁ xs) e.get) := by
  change lookCfg (.inl a.k₁) bodyRevLabel a.initialState
    (joined (haltList a xs).stk e.get) = _
  rw [halt_stacks]

private theorem joined_empty :
    joined (a := a) (C := C) (fun _ => []) (ExtraStacks.get {}) = fun _ => [] := by
  funext k
  cases k with
  | inl k => rfl
  | inr k => cases k <;> rfl

private theorem start_run (ws : List (Source a C)) :
    (framed a C).step (initList (framed a C) ws) = some (scanCfg ws [] []) := by
  change some (TM2.stepAux (look (.inr .input) scanLabel) (a.initialState, start)
    (initList (framed a C) ws).stk) = _
  rw [init_stacks]
  change some (TM2.stepAux (look (.inr .input) scanLabel) (a.initialState, start)
    (update (fun _ => []) (.inr .input) ws)) = _
  rw [← joined_empty, joined_update_extra, ExtraStacks.update_input]
  rfl

private theorem frame_halt (ws : List (Target a C)) :
    (⟨none, (a.initialState, start), joined (fun _ => [])
      (ExtraStacks.get {output := ws})⟩ : Cfg a C) = haltList (framed a C) ws := by
  change TM2.Cfg.mk none (a.initialState, start) (joined (fun _ => [])
    (ExtraStacks.get {output := ws})) =
    TM2.Cfg.mk none (a.initialState, start) (haltList (framed a C) ws).stk
  rw [halt_stacks]
  change TM2.Cfg.mk none (a.initialState, start) (joined (fun _ => [])
    (ExtraStacks.get {output := ws})) = TM2.Cfg.mk none (a.initialState, start)
      (update (fun _ => []) (.inr .output) ws)
  conv_rhs => rw [← joined_empty, joined_update_extra, ExtraStacks.update_output]

private theorem feed_run (ls : List (a.Γ a.k₀)) (cs : List C) :
    (flip bind (framed a C).step)^[ls.length + 1]
        (some (lookCfg (.inr .pending) feedLabel a.initialState
          (joined (fun _ => []) (ExtraStacks.get {pending := ls.reverse, context := cs})))) =
      some (bodyCfg {context := cs} (initList a ls)) := by
  have move := move_run (.inr .pending) (.inl a.k₀) (by simp) id feedLabel
    (enterBody a C) (fun _ => rfl) a.initialState
    (joined (fun _ => []) (ExtraStacks.get {context := cs})) ls.reverse []
  simpa only [joined_update_extra, ExtraStacks.update_pending, joined_update_body,
    List.length_reverse, List.reverse_reverse, List.map_id, List.append_nil, update_eq_self,
    enterBody, TM2.stepAux, body_init] using move

private theorem body_rev_run (out : List (a.Γ a.k₁)) (cs : List C) :
    (flip bind (framed a C).step)^[out.length + 1]
        (some (bodyCfg {context := cs} (haltList a out))) =
      some (lookCfg (.inr .bodyForward) bodyOutLabel a.initialState
        (joined (fun _ => []) (ExtraStacks.get {bodyForward := out.reverse, context := cs}))) := by
  have move := move_run (.inl a.k₁) (.inr .bodyForward) (by simp) id bodyRevLabel
    (look (.inr .bodyForward) bodyOutLabel) (fun _ => rfl) a.initialState
    (joined (fun _ => []) (ExtraStacks.get {context := cs})) out []
  simpa only [joined_update_extra, ExtraStacks.update_bodyForward, joined_update_body,
    List.map_id, List.append_nil, update_eq_self, look_stepAux, body_halt] using move

private theorem body_out_run (out : List (a.Γ a.k₁)) (cs : List C) :
    (flip bind (framed a C).step)^[out.length + 1]
        (some (lookCfg (.inr .bodyForward) bodyOutLabel a.initialState
          (joined (fun _ => []) (ExtraStacks.get {bodyForward := out.reverse, context := cs})))) =
      some (lookCfg (.inr .context) ctxRevLabel a.initialState
        (joined (fun _ => []) (ExtraStacks.get {output := out.map Sum.inl, context := cs}))) := by
  have move := move_run (.inr .bodyForward) (.inr .output) (by simp)
    Sum.inl bodyOutLabel (look (.inr .context) ctxRevLabel) (fun _ => rfl) a.initialState
    (joined (fun _ => []) (ExtraStacks.get {context := cs})) out.reverse []
  simpa only [joined_update_extra, ExtraStacks.update_bodyForward, ExtraStacks.update_output,
    List.length_reverse, List.reverse_reverse, List.append_nil, look_stepAux] using move

private theorem ctx_rev_run (cs : List C) (out : List (Target a C)) :
    (flip bind (framed a C).step)^[cs.length + 1]
        (some (lookCfg (.inr .context) ctxRevLabel a.initialState
          (joined (fun _ => []) (ExtraStacks.get {context := cs, output := out})))) =
      some (lookCfg (.inr .contextForward) ctxOutLabel a.initialState
        (joined (fun _ => []) (ExtraStacks.get {contextForward := cs.reverse, output := out}))) := by
  have move := move_run (.inr .context) (.inr .contextForward) (by simp)
    id ctxRevLabel (look (.inr .contextForward) ctxOutLabel) (fun _ => rfl) a.initialState
    (joined (fun _ => []) (ExtraStacks.get {output := out})) cs []
  simpa only [joined_update_extra, ExtraStacks.update_context, ExtraStacks.update_contextForward,
    List.map_id, List.append_nil, look_stepAux] using move

private theorem ctx_out_run (cs : List C) (out : List (Target a C)) :
    (flip bind (framed a C).step)^[cs.length + 1]
        (some (lookCfg (.inr .contextForward) ctxOutLabel a.initialState
          (joined (fun _ => []) (ExtraStacks.get {contextForward := cs.reverse, output := out})))) =
      some (haltList (framed a C) (cs.map Sum.inr ++ out)) := by
  have move := move_run (.inr .contextForward) (.inr .output) (by simp)
    Sum.inr ctxOutLabel finish (fun _ => rfl) a.initialState
    (joined (fun _ => []) (ExtraStacks.get {})) cs.reverse out
  simpa only [joined_update_extra, ExtraStacks.update_contextForward, ExtraStacks.update_output,
    List.length_reverse, List.reverse_reverse, finish, TM2.stepAux, frame_halt] using move

-- There are six passes with one transition at the end of each pass, plus
-- the initial transition. Each pass takes one further step per symbol.
def frame_outputs (ws : List (Source a C)) (out : List (a.Γ a.k₁)) (n : ℕ)
    (h : TM2OutputsInTime a (ws.filterMap Sum.getLeft?) (some out) n) :
    TM2OutputsInTime (framed a C) ws
      (some ((ws.filterMap Sum.getRight?).reverse.map Sum.inr ++ out.map Sum.inl))
      (n + 4 * ws.length + 2 * out.length + 7) := by
  let ls := ws.filterMap Sum.getLeft?
  let cs := ws.filterMap Sum.getRight?
  have scan := scan_run ws [] []
  simp only [List.append_nil] at scan
  have feed := feed_run ls cs.reverse
  have body := iterate_some (bodyCfg {context := cs.reverse})
    (liftBody_step {context := cs.reverse}) h.evals_in_steps
  have bodyRev := body_rev_run out cs.reverse
  have bodyOut := body_out_run out cs.reverse
  have contextRev := ctx_rev_run cs.reverse (out.map Sum.inl)
  have contextOut := ctx_out_run cs.reverse (out.map Sum.inl)
  refine ⟨⟨(cs.reverse.length + 1) + (cs.reverse.length + 1) +
    (out.length + 1) + (out.length + 1) + h.steps + (ls.length + 1) +
    (ws.length + 1) + 1, ?_⟩, ?_⟩
  · rw [iterate_add_apply, iterate_one]
    change (flip bind (framed a C).step)^[(_ + _) + (ws.length + 1)]
      ((framed a C).step (initList (framed a C) ws)) = _
    rw [start_run, iterate_add_apply, scan, iterate_add_apply, feed,
      iterate_add_apply, body, iterate_add_apply, bodyRev, iterate_add_apply, bodyOut,
      iterate_add_apply, contextRev, contextOut]
    rfl
  · have hl := List.length_filterMap_le Sum.getLeft? ws
    have hc := List.length_filterMap_le Sum.getRight? ws
    have hn := h.steps_le_m
    simp only [List.length_reverse] at *
    dsimp [ls, cs] at *
    omega

end Run

private theorem filterMap_sumCongr_left {A X : Type} (i : A ≃ X)
    (ws : List (A ⊕ C)) :
    (ws.map (i.sumCongr (Equiv.refl C))).filterMap Sum.getLeft? =
      (ws.filterMap Sum.getLeft?).map i := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    cases x <;> simp [Equiv.sumCongr_apply, Sum.getLeft?, ih]

private theorem filterMap_sumCongr_right {A X : Type} (i : A ≃ X)
    (ws : List (A ⊕ C)) :
    (ws.map (i.sumCongr (Equiv.refl C))).filterMap Sum.getRight? =
      ws.filterMap Sum.getRight? := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
    cases x <;> simp [Equiv.sumCongr_apply, Sum.getRight?, ih]

/-- Run a word computation on the left-tagged subsequence and append the
unchanged right-tagged subsequence. Each subsequence retains its input order. -/
theorem WordTime.frame {I : Type*} {A B C : Type} [Fintype C]
    (w : I → List (A ⊕ C)) {y : I → List B}
    (h : WordTime (fun t => (w t).filterMap Sum.getLeft?) y) :
    WordTime w (fun t => (y t).map Sum.inl ++ ((w t).filterMap Sum.getRight?).map Sum.inr) := by
  obtain ⟨m, fm, i, o, p, ht⟩ := h
  letI := fm m.k₁
  let ei := i.sumCongr (Equiv.refl C)
  let eo := o.sumCongr (Equiv.refl C)
  refine ⟨framed m C, framedFintype m C fm, ei, eo, p + p + p + X + X + X + X + 7, ?_⟩
  intro t
  obtain ⟨hy, ⟨hm⟩⟩ := ht t
  dsimp only at hy hm
  let ws := (w t).map ei
  have hw : ws.filterMap Sum.getLeft? = ((w t).filterMap Sum.getLeft?).map i :=
    filterMap_sumCongr_left i (w t)
  have hc : ws.filterMap Sum.getRight? = (w t).filterMap Sum.getRight? :=
    filterMap_sumCongr_right i (w t)
  rw [← hw] at hm
  let run := frame_outputs ws ((y t).reverse.map o) _ hm
  have hr : (ws.filterMap Sum.getRight?).reverse.map Sum.inr ++
      ((y t).reverse.map o).map Sum.inl =
        (((y t).map Sum.inl ++ ((w t).filterMap Sum.getRight?).map Sum.inr).reverse.map eo) := by
    rw [hc, List.reverse_append, List.map_append]
    simp only [List.reverse_map, List.map_map, eo, Equiv.sumCongr_apply,
      Function.comp_def, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  have hl := List.length_filterMap_le Sum.getLeft? (w t)
  have hctx := List.length_filterMap_le Sum.getRight? (w t)
  have hp := poly_eval_mono p hl
  simp only [eval_add, eval_X, eval_ofNat]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · change Nonempty (TM2OutputsInTime (framed m C) ws (some _) _)
    erw [← hr]
    refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
    simp only [ws, List.length_map, List.length_reverse]
    omega

#print axioms frame_outputs
#print axioms WordTime.frame

end Andreev.Bit
