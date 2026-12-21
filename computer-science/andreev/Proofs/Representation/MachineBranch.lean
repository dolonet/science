import WordTime

namespace Andreev.Bit

open Turing Function Polynomial

/-!
The public interface is `branchTag` and `WordTime.branch`. For families
`x : I → List A`, `y : I → List B` over finite alphabets and `b : I → Bool`,
the theorem extends the two `WordTime` witnesses on the subtypes
`{i // b i = true}` and `{i // b i = false}` to
`WordTime (fun i => branchTag (b i) (x i)) y`.
-/

/-- Prefix a payload with the Boolean tag used by the branching machine. -/
def branchTag {A : Type} (b : Bool) (x : List A) : List (Bool ⊕ A) :=
  Sum.inl b :: x.map Sum.inr

private structure BranchProgram (A B : Type) where
  machine : Bool → FinTM2
  finite : ∀ b k, Fintype ((machine b).Γ k)
  input : ∀ b, A ≃ (machine b).Γ (machine b).k₀
  output : ∀ b, B ≃ (machine b).Γ (machine b).k₁

namespace BranchProgram

variable {A B : Type} (P : BranchProgram A B)

private abbrev K := Fin 4 ⊕ (Σ b : Bool, (P.machine b).K)

private abbrev inputKey : P.K := .inl 0
private abbrev inputBuffer : P.K := .inl 1
private abbrev outputBuffer : P.K := .inl 2
private abbrev outputKey : P.K := .inl 3
private abbrev branchKey (b : Bool) (k : (P.machine b).K) : P.K := .inr ⟨b, k⟩

private abbrev Γ : P.K → Type
  | .inl 0 => Bool ⊕ A
  | .inl 1 => A
  | .inl 2 => B
  | .inl _ => B
  | .inr ⟨b, k⟩ => (P.machine b).Γ k

private def finiteΓ [Fintype A] [Fintype B] : ∀ k, Fintype (P.Γ k)
  | .inl 0 => inferInstanceAs (Fintype (Bool ⊕ A))
  | .inl 1 => inferInstanceAs (Fintype A)
  | .inl 2 => inferInstanceAs (Fintype B)
  | .inl ⟨_n+3, _⟩ => inferInstanceAs (Fintype B)
  | .inr ⟨b, k⟩ => P.finite b k

private abbrev Phase := Bool × Fin 4

-- Each phase reverses its source onto a distinct stack. Two phases
-- on either side of the simulation preserve the original word order.
private abbrev source : Phase → P.K
  | (_, 0) => P.inputKey
  | (_, 1) => P.inputBuffer
  | (b, 2) => P.branchKey b (P.machine b).k₁
  | (_, _) => P.outputBuffer

private abbrev target : Phase → P.K
  | (_, 0) => P.inputBuffer
  | (b, 1) => P.branchKey b (P.machine b).k₀
  | (_, 2) => P.outputBuffer
  | (_, _) => P.outputKey

private theorem target_ne_source (p : Phase) : P.target p ≠ P.source p := by
  rcases p with ⟨b, ⟨n, hn⟩⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [target, source, inputKey, inputBuffer, outputBuffer, outputKey,
    branchKey]

private def convert (p : Phase) : P.Γ (P.source p) → Option (P.Γ (P.target p)) :=
  match p with
  | (_, 0) => fun
    | .inl _ => none
    | .inr x => some x
  | (b, 1) => fun x => some (P.input b x)
  | (b, 2) => fun y => some ((P.output b).symm y)
  | (_, ⟨_n+3, _⟩) => fun y => some y

private abbrev Label :=
  Option Phase ⊕ ((Σ b : Bool, (P.machine b).Λ) ⊕ (Σ p : Phase, Option (P.Γ (P.source p))))

private abbrev States := ∀ b : Bool, (P.machine b).σ
private abbrev State := P.States × P.Label
private abbrev Stmt := TM2.Stmt P.Γ P.Label P.State
private abbrev Cfg := TM2.Cfg P.Γ P.Label P.State
private abbrev Stacks := ∀ k, List (P.Γ k)

private abbrev readTag : P.Label := .inl none
private abbrev start (p : Phase) : P.Label := .inl (some p)
private abbrev run (b : Bool) (l : (P.machine b).Λ) : P.Label := .inr (.inl ⟨b, l⟩)
private abbrev move (p : Phase) (x : Option (P.Γ (P.source p))) : P.Label := .inr (.inr ⟨p, x⟩)

private def initialStates : P.States := fun b => (P.machine b).initialState
private abbrev initial : P.State := (P.initialStates, P.readTag)

private def finish : Phase → Option P.Label
  | (b, 0) => some (P.start (b, 1))
  | (b, 1) => some (P.run b (P.machine b).main)
  | (b, 2) => some (P.start (b, 3))
  | (_, _) => none

private def startStmt (p : Phase) : P.Stmt :=
  .peek (P.source p) (fun s x => (s.1, P.move p x)) (.goto Prod.snd)

private def finishStmt (p : Phase) : P.Stmt :=
  .load (fun s => (s.1, P.readTag)) (match P.finish p with
    | some l => .goto fun _ => l
    | none => .halt)

private def moveStmt (p : Phase) : Option (P.Γ (P.source p)) → P.Stmt
  | none => P.finishStmt p
  | some x => .pop (P.source p) (fun s _ => s)
      (match P.convert p x with
      | some y => .push (P.target p) (fun _ => y) (P.startStmt p)
      | none => P.startStmt p)

private def readStmt : P.Stmt :=
  .pop P.inputKey (fun s x => (s.1, P.start
    ((match x with | some (Sum.inl b) => b | _ => false), 0)))
    (.goto Prod.snd)

private def lift (b : Bool) : (P.machine b).Stmt → P.Stmt
  | .push k f q => .push (P.branchKey b k) (fun s => f (s.1 b)) (lift b q)
  | .peek k f q => .peek (P.branchKey b k)
      (fun s x => (update s.1 b (f (s.1 b) x), s.2)) (lift b q)
  | .pop k f q => .pop (P.branchKey b k)
      (fun s x => (update s.1 b (f (s.1 b) x), s.2)) (lift b q)
  | .load f q => .load (fun s => (update s.1 b (f (s.1 b)), s.2)) (lift b q)
  | .branch f q r => .branch (fun s => f (s.1 b)) (lift b q) (lift b r)
  | .goto f => .goto fun s => P.run b (f (s.1 b))
  -- A simulated halt starts the output transfer for the same branch.
  | .halt => .goto fun _ => P.start (b, 2)

private def program : P.Label → P.Stmt
  | .inl none => P.readStmt
  | .inl (some p) => P.startStmt p
  | .inr (.inl ⟨b, l⟩) => P.lift b ((P.machine b).m l)
  | .inr (.inr ⟨p, x⟩) => P.moveStmt p x

private def tm [Fintype A] [Fintype B] : FinTM2 := by
  letI (b : Bool) := (P.machine b).kFin
  letI (b : Bool) := (P.machine b).ΛFin
  letI (b : Bool) := (P.machine b).σFin
  have finInput : Fintype (P.Γ P.inputKey) := inferInstanceAs (Fintype (Bool ⊕ A))
  letI : Fintype (Σ p : Phase, Option (P.Γ (P.source p))) :=
    @Sigma.instFintype Phase (fun p => Option (P.Γ (P.source p))) (fun p => by
      letI := P.finiteΓ (P.source p)
      exact inferInstance) inferInstance
  exact
    { K := P.K
      kDecidableEq := inferInstance
      kFin := inferInstance
      k₀ := P.inputKey
      k₁ := P.outputKey
      Γ := P.Γ
      Λ := P.Label
      main := P.readTag
      ΛFin := inferInstance
      σ := P.State
      initialState := P.initial
      σFin := inferInstance
      Γk₀Fin := finInput
      m := P.program }

private def oneStack (k : P.K) (xs : List (P.Γ k)) : P.Stacks :=
  update (fun _ => []) k xs

private theorem update_empty (k : P.K) :
    P.oneStack k [] = fun _ => [] :=
  update_eq_self k (fun _ => [])

private theorem oneStack_at (k : P.K) (xs : List (P.Γ k)) : P.oneStack k xs k = xs :=
  update_same _ _ _

private def twoStacks (p : Phase) (xs : List (P.Γ (P.source p)))
    (acc : List (P.Γ (P.target p))) : P.Stacks :=
  update (P.oneStack (P.target p) acc) (P.source p) xs

private theorem twoStacks_at_source (p : Phase) (xs : List (P.Γ (P.source p)))
    (acc : List (P.Γ (P.target p))) : P.twoStacks p xs acc (P.source p) = xs :=
  update_same _ _ _

private theorem twoStacks_at_target (p : Phase) (xs : List (P.Γ (P.source p)))
    (acc : List (P.Γ (P.target p))) : P.twoStacks p xs acc (P.target p) = acc := by
  rw [twoStacks, update_noteq (P.target_ne_source p), oneStack_at]

private theorem twoStacks_push (p : Phase) (xs : List (P.Γ (P.source p)))
    (acc : List (P.Γ (P.target p))) :
    update (P.twoStacks p xs acc) (P.target p) =
      fun ys => P.twoStacks p xs ys := by
  funext ys
  unfold twoStacks oneStack
  rw [update_comm (P.target_ne_source p).symm, update_idem]

private theorem empty_source (p : Phase) (acc : List (P.Γ (P.target p))) :
    P.twoStacks p [] acc = P.oneStack (P.target p) acc := by
  have h : P.oneStack (P.target p) acc (P.source p) = [] :=
    update_noteq (P.target_ne_source p).symm _ _
  rw [twoStacks, ← h, update_eq_self]

private def readyCfg (p : Phase) (v : P.Label) (xs : List (P.Γ (P.source p))) : P.Cfg :=
  ⟨some (P.start p), (P.initialStates, v), P.oneStack (P.source p) xs⟩

private def moveCfg (p : Phase) (xs : List (P.Γ (P.source p)))
    (acc : List (P.Γ (P.target p))) : P.Cfg :=
  ⟨some (P.move p xs.head?), (P.initialStates, P.move p xs.head?), P.twoStacks p xs acc⟩

private def doneCfg (p : Phase) (acc : List (P.Γ (P.target p))) : P.Cfg :=
  ⟨P.finish p, P.initial, P.oneStack (P.target p) acc⟩

variable [Fintype A] [Fintype B]

private theorem start_step (p : Phase) (v : P.Label) (xs : List (P.Γ (P.source p))) :
    P.tm.step (P.readyCfg p v xs) = some (P.moveCfg p xs []) := by
  change some (TM2.stepAux (P.startStmt p) _ _) = _
  simp [startStmt, moveCfg, oneStack_at, twoStacks, update_empty, oneStack]

private theorem finish_step (p : Phase) (acc : List (P.Γ (P.target p))) :
    P.tm.step (P.moveCfg p [] acc) = some (P.doneCfg p acc) := by
  change some (TM2.stepAux (P.finishStmt p) _ _) = _
  simp only [finishStmt, TM2.stepAux, doneCfg, empty_source]
  cases P.finish p <;> rfl

private theorem move_step (p : Phase) (x : P.Γ (P.source p)) (y : P.Γ (P.target p))
    (h : P.convert p x = some y)
    (xs : List (P.Γ (P.source p))) (acc : List (P.Γ (P.target p))) :
    P.tm.step (P.moveCfg p (x :: xs) acc) = some (P.moveCfg p xs (y :: acc)) := by
  change some (TM2.stepAux (P.moveStmt p (some x)) _ _) = _
  have pop_update : update (P.twoStacks p (x :: xs) acc) (P.source p) xs =
      P.twoStacks p xs acc := by simp [twoStacks]
  simp only [moveStmt, h, TM2.stepAux, twoStacks_at_source, List.head?, List.tail_cons,
    pop_update, twoStacks_at_target, twoStacks_push, startStmt, moveCfg]

private theorem move_run (p : Phase) {α : Type} (f : α → P.Γ (P.source p))
    (g : α → P.Γ (P.target p)) (h : ∀ a, P.convert p (f a) = some (g a))
    (xs : List α) (acc : List (P.Γ (P.target p))) :
    (flip bind P.tm.step)^[xs.length + 1] (some (P.moveCfg p (xs.map f) acc)) =
      some (P.doneCfg p (xs.reverse.map g ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    simpa only [List.length_nil, List.reverse_nil, List.map_nil, List.nil_append] using
      P.finish_step p acc
  | cons a xs ih =>
    rw [List.length_cons, iterate_succ_apply, List.map_cons]
    change (flip bind P.tm.step)^[xs.length + 1]
      (P.tm.step (P.moveCfg p (f a :: xs.map f) acc)) = _
    rw [P.move_step p _ _ (h a), ih]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private def transfer_run (p : Phase) {α : Type} (f : α → P.Γ (P.source p))
    (g : α → P.Γ (P.target p)) (h : ∀ a, P.convert p (f a) = some (g a))
    (xs : List α) (v : P.Label) :
    EvalsToInTime P.tm.step (P.readyCfg p v (xs.map f))
      (some (P.doneCfg p (xs.reverse.map g))) (xs.length + 2) := by
  refine ⟨⟨xs.length + 2, ?_⟩, le_rfl⟩
  rw [iterate_succ_apply]
  change (flip bind P.tm.step)^[xs.length + 1]
    (P.tm.step (P.readyCfg p v (xs.map f))) = _
  rw [P.start_step]
  simpa only [List.append_nil] using P.move_run p f g h xs []

private theorem init_stacks (m : FinTM2) (xs : List (m.Γ m.k₀)) :
    (initList m xs).stk = update (fun _ => []) m.k₀ xs := by
  funext k
  by_cases h : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

private theorem halt_stacks (m : FinTM2) (ys : List (m.Γ m.k₁)) :
    (haltList m ys).stk = update (fun _ => []) m.k₁ ys := by
  funext k
  by_cases h : k = m.k₁
  · subst k
    simp [haltList]
  · simp [haltList, h]

private def read_run (b : Bool) (xs : List A) :
    EvalsToInTime P.tm.step (initList P.tm (branchTag b xs))
      (some (P.readyCfg (b, 0) (P.start (b, 0)) (xs.map Sum.inr))) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  change some (TM2.stepAux P.readStmt P.initial (initList P.tm (branchTag b xs)).stk) = _
  rw [init_stacks]
  change some (TM2.stepAux P.readStmt P.initial (P.oneStack P.inputKey (branchTag b xs))) = _
  simp [readStmt, oneStack_at, branchTag, readyCfg, oneStack]

private def emptyMachineStacks : ∀ b : Bool, ∀ k, List ((P.machine b).Γ k) :=
  fun _ _ => []

private def simStacks (b : Bool) (s : ∀ k, List ((P.machine b).Γ k)) : P.Stacks
  | .inl _ => []
  | .inr ⟨c, k⟩ =>
    update P.emptyMachineStacks b s c k

private theorem simStacks_get (b : Bool) (s : ∀ k, List ((P.machine b).Γ k))
    (k : (P.machine b).K) : P.simStacks b s (P.branchKey b k) = s k := by
  simp [simStacks, branchKey]

private theorem simStacks_update (b : Bool) (s : ∀ k, List ((P.machine b).Γ k))
    (k : (P.machine b).K) (xs : List ((P.machine b).Γ k)) :
    update (P.simStacks b s) (P.branchKey b k) xs = P.simStacks b (update s k xs) := by
  funext j
  rcases j with j | ⟨c, j⟩
  · rw [update_noteq Sum.inl_ne_inr]
    rfl
  · by_cases h : c = b
    · subst c
      by_cases hj : j = k
      · subst j
        simp [simStacks_get]
      · have hk : P.branchKey b j ≠ P.branchKey b k := by
          intro he
          exact hj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2)
        rw [update_noteq hk, simStacks_get, simStacks_get, update_noteq hj]
    · have hk : P.branchKey c j ≠ P.branchKey b k := by
        intro he
        exact h (congrArg Sigma.fst (Sum.inr.inj he))
      simp [simStacks, branchKey, update_noteq hk, update_noteq h]

private theorem simStacks_one (b : Bool) (k : (P.machine b).K)
    (xs : List ((P.machine b).Γ k)) :
    P.simStacks b (update (fun _ => []) k xs) = P.oneStack (P.branchKey b k) xs := by
  rw [← P.simStacks_update]
  have h : P.simStacks b (fun _ => []) = fun _ => [] := by
    funext j
    rcases j with j | ⟨c, j⟩
    · rfl
    · change update P.emptyMachineStacks b (P.emptyMachineStacks b) c j = []
      rw [update_eq_self]
      rfl
  rw [h]
  rfl

private def simCfg (b : Bool) (q : (P.machine b).Cfg) : P.Cfg :=
  ⟨some (match q.l with | some l => P.run b l | none => P.start (b, 2)),
    (update P.initialStates b q.var, P.readTag), P.simStacks b q.stk⟩

private theorem lift_stepAux (b : Bool) (q : (P.machine b).Stmt) (v : (P.machine b).σ)
    (s : ∀ k, List ((P.machine b).Γ k)) :
    TM2.stepAux (P.lift b q) (update P.initialStates b v, P.readTag) (P.simStacks b s) =
      P.simCfg b (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simpa only [lift, TM2.stepAux, update_same, simStacks_get, simStacks_update] using
      ih v (update s k (f v :: s k))
  | peek k f q ih =>
    simpa only [lift, TM2.stepAux, update_same, simStacks_get, update_idem] using
      ih (f v (s k).head?) s
  | pop k f q ih =>
    simpa only [lift, TM2.stepAux, update_same, simStacks_get, simStacks_update, update_idem] using
      ih (f v (s k).head?) (update s k (s k).tail)
  | load f q ih =>
    simpa only [lift, TM2.stepAux, update_same, update_idem] using ih (f v) s
  | branch f q r ihq ihr =>
    cases h : f v <;> simp [lift, h, ihq, ihr]
  | goto f => simp [lift, simCfg]
  | halt => rfl

private theorem lift_step (b : Bool) {q r : (P.machine b).Cfg}
    (h : (P.machine b).step q = some r) :
    P.tm.step (P.simCfg b q) = some (P.simCfg b r) := by
  rcases q with ⟨l, v, s⟩
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux ((P.machine b).m l) v s) = some r at h
    cases h
    exact congrArg some (P.lift_stepAux b ((P.machine b).m l) v s)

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

private theorem sim_init (b : Bool) (xs : List ((P.machine b).Γ (P.machine b).k₀)) :
    P.simCfg b (initList (P.machine b) xs) = P.doneCfg (b, 1) xs := by
  change (⟨some (P.run b (P.machine b).main),
    (update P.initialStates b (P.machine b).initialState, P.readTag),
    P.simStacks b (initList (P.machine b) xs).stk⟩ : P.Cfg) = P.doneCfg (b, 1) xs
  rw [init_stacks, P.simStacks_one]
  have hs : update P.initialStates b (P.machine b).initialState = P.initialStates :=
    update_eq_self b P.initialStates
  rw [hs]
  rfl

private theorem sim_halt (b : Bool) (ys : List ((P.machine b).Γ (P.machine b).k₁)) :
    P.simCfg b (haltList (P.machine b) ys) = P.readyCfg (b, 2) P.readTag ys := by
  change (⟨some (P.start (b, 2)),
    (update P.initialStates b (P.machine b).initialState, P.readTag),
    P.simStacks b (haltList (P.machine b) ys).stk⟩ : P.Cfg) = P.readyCfg (b, 2) P.readTag ys
  rw [halt_stacks, P.simStacks_one]
  have hs : update P.initialStates b (P.machine b).initialState = P.initialStates :=
    update_eq_self b P.initialStates
  rw [hs]
  rfl

private def sim_run (b : Bool) {xs : List ((P.machine b).Γ (P.machine b).k₀)}
    {ys : List ((P.machine b).Γ (P.machine b).k₁)} {n : ℕ}
    (h : TM2OutputsInTime (P.machine b) xs (some ys) n) :
    EvalsToInTime P.tm.step (P.doneCfg (b, 1) xs)
      (some (P.readyCfg (b, 2) P.readTag ys)) n := by
  have hr := iterate_some (P.simCfg b) (P.lift_step b) h.evals_in_steps
  rw [P.sim_init, P.sim_halt] at hr
  exact ⟨⟨h.steps, hr⟩, h.steps_le_m⟩

private def branch_run (b : Bool) (xs : List A) (ys : List B) {n : ℕ}
    (h : TM2OutputsInTime (P.machine b) (xs.map (P.input b))
      (some (ys.reverse.map (P.output b))) n) :
    TM2OutputsInTime P.tm (branchTag b xs) (some ys.reverse)
      (n + 2 * xs.length + 2 * ys.length + 9) := by
  have read := P.read_run b xs
  have copyIn := P.transfer_run (b, 0) Sum.inr id (fun _ => rfl) xs (P.start (b, 0))
  simp only [List.map_id] at copyIn
  have loadIn := P.transfer_run (b, 1) id (P.input b) (fun _ => rfl) xs.reverse P.readTag
  simp only [List.map_id, List.reverse_reverse] at loadIn
  have choose := P.sim_run b h
  have copyOut := P.transfer_run (b, 2) (P.output b) id (fun a => by
    change some ((P.output b).symm (P.output b a)) = some a
    simp) ys.reverse P.readTag
  simp only [List.map_id, List.reverse_reverse] at copyOut
  have loadOut := P.transfer_run (b, 3) id id (fun _ => rfl) ys P.readTag
  simp only [List.map_id] at loadOut
  change EvalsToInTime P.tm.step (P.doneCfg (b, 0) xs.reverse)
    (some (P.doneCfg (b, 1) (xs.map (P.input b)))) _ at loadIn
  change EvalsToInTime P.tm.step (P.doneCfg (b, 2) ys)
    (some (P.doneCfg (b, 3) ys.reverse)) _ at loadOut
  have hhalt : P.doneCfg (b, 3) ys.reverse = haltList P.tm ys.reverse := by
    change (⟨none, P.initial, P.oneStack P.outputKey ys.reverse⟩ : P.Cfg) =
      haltList P.tm ys.reverse
    exact congrArg (TM2.Cfg.mk none P.initial) (halt_stacks P.tm ys.reverse).symm
  rw [hhalt] at loadOut
  have h1 := EvalsToInTime.trans _ _ _ _ _ _ read copyIn
  have h2 := EvalsToInTime.trans _ _ _ _ _ _ h1 loadIn
  have h3 := EvalsToInTime.trans _ _ _ _ _ _ h2 choose
  have h4 := EvalsToInTime.trans _ _ _ _ _ _ h3 copyOut
  have h5 := EvalsToInTime.trans _ _ _ _ _ _ h4 loadOut
  refine ⟨h5.toEvalsTo, h5.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

end BranchProgram

/-- Run the true or false machine according to the first symbol of the input.
Only termination on the selected branch's promised inputs is needed. -/
theorem WordTime.branch {I : Type*} {A B : Type} [Fintype A] [Fintype B]
    {x : I → List A} {y : I → List B} (b : I → Bool)
    (ht : WordTime (fun i : {i // b i = true} => x i.val) (fun i => y i.val))
    (hf : WordTime (fun i : {i // b i = false} => x i.val) (fun i => y i.val)) :
    WordTime (fun i => branchTag (b i) (x i)) y := by
  obtain ⟨mt, ft, it, ot, pt, rt⟩ := ht
  obtain ⟨mf, ff, inputFalse, outputFalse, pf, rf⟩ := hf
  let P : BranchProgram A B :=
    { machine := fun c => Bool.rec mf mt c
      finite := fun c => by cases c; exact ff; exact ft
      input := fun c => by cases c; exact inputFalse; exact it
      output := fun c => by cases c; exact outputFalse; exact ot }
  let branchBound : Bool → Polynomial ℕ := fun c => cond c pt pf
  have selected (t : I) :
      (y t).length ≤ (branchBound (b t)).eval (x t).length ∧
        Nonempty (TM2OutputsInTime (P.machine (b t)) ((x t).map (P.input (b t)))
          (some ((y t).reverse.map (P.output (b t)))) ((branchBound (b t)).eval (x t).length)) := by
    cases hb : b t with
    | false => exact rf ⟨t, hb⟩
    | true => exact rt ⟨t, hb⟩
  -- The selected polynomial bounds both its running time and its output length.
  refine ⟨P.tm, P.finiteΓ, Equiv.refl (Bool ⊕ A), Equiv.refl B,
    C 2 * X + C 3 * (pt + pf) + C 9, ?_⟩
  intro t
  obtain ⟨hSize, ⟨hRun⟩⟩ := selected t
  have hTime := P.branch_run (b t) (x t) (y t) hRun
  have hSelected : (branchBound (b t)).eval (x t).length ≤ (pt + pf).eval (x t).length := by
    cases b t <;> simp only [branchBound, cond, eval_add] <;> omega
  have hBound := poly_eval_mono (pt + pf) (Nat.le_succ (x t).length)
  simp only [eval_add, eval_mul, eval_C, eval_X, branchTag, List.length_cons, List.length_map]
    at hBound ⊢
  change _ ≤ _ ∧ Nonempty (TM2OutputsInTime P.tm ((branchTag (b t) (x t)).map id)
    (some ((y t).reverse.map id)) _)
  simp only [List.map_id]
  simp only [eval_add] at hSelected
  exact ⟨by omega, ⟨⟨hTime.toEvalsTo, hTime.steps_le_m.trans (by omega)⟩⟩⟩

#print axioms branchTag
#print axioms WordTime.branch

end Andreev.Bit
