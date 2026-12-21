import ReadProgram

namespace Andreev.Bit

open Turing
open Function

private inductive ReadStack
  | input | marks | output
  deriving DecidableEq

private instance : Fintype ReadStack :=
  Fintype.ofList [.input, .marks, .output] (by intro k; cases k <;> simp)

private inductive ReadPhase
  | main | skip | build | discard
  deriving DecidableEq

private instance : Fintype ReadPhase :=
  Fintype.ofList [.main, .skip, .build, .discard] (by intro p; cases p <;> simp)

private abbrev Register := Option Token × Bool

private def ready : Register := (none, false)

private def Alphabet : ReadStack → Type
  | .input => Token
  | .marks => Unit
  | .output => Bool

private abbrev Program := TM2.Stmt Alphabet ReadPhase Register

private def readInput (r : Register) (tok : Option Token) : Register := (tok, r.2)

private def readMark (r : Register) (mark : Option Unit) : Register := (r.1, mark.isSome)

private def onToken (tok : Token) (yes no : Program) : Program :=
  .branch (fun r => decide (r.1 = some tok)) yes no

private def advance (p : ReadPhase) : Program :=
  .load (fun _ => ready) (.goto (fun _ => p))

private def finish : Program :=
  .load (fun _ => ready) .halt

private def mark (next : Program) : Program :=
  .push .marks (fun _ => ()) next

/-- Select the next entry if the counter is empty. Otherwise skip one more entry. -/
private def seek : Program :=
  .peek .marks readMark (.branch (fun r => r.2) (advance .skip) (advance .build))

private def program (p : ReadPhase) : Program :=
  .pop .input readInput <|
    match p with
    | .main =>
        onToken .inc (mark (advance .main)) <|
        onToken .nop (advance .main) <|
        onToken .start seek <|
        onToken .emit (.pop .marks readMark (.push .output (fun r => r.2) (advance .main)))
          finish
    | .skip =>
        onToken .tick (advance .skip) <|
        onToken .sep (.pop .marks readMark seek) finish
    | .build =>
        onToken .tick (mark (advance .build)) <|
        onToken .sep (advance .discard) finish
    | .discard =>
        onToken .tick (advance .discard) <|
        onToken .sep (advance .discard) <|
        onToken .stop (advance .main) finish

/-- Read the unary table program on the input stack. The marks stack stores the
counter, and the output stack stores the emitted bits in reverse order. -/
def readMachine : FinTM2 where
  K := ReadStack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := ReadPhase
  main := .main
  σ := Register
  initialState := ready
  Γk₀Fin := inferInstanceAs (Fintype Token)
  m := program

/-- The input, marks and output stacks all have finite symbol alphabets. -/
def readMachineStackFintype (k : readMachine.K) : Fintype (readMachine.Γ k) :=
  match k with
  | .input => inferInstanceAs (Fintype Token)
  | .marks => inferInstanceAs (Fintype Unit)
  | .output => inferInstanceAs (Fintype Bool)

private def stacks (input : List Token) (marks : List Unit) (output : List Bool) :
    (k : ReadStack) → List (Alphabet k)
  | .input => input
  | .marks => marks
  | .output => output

@[local simp] private theorem updateInput (input next : List Token) (marks : List Unit)
    (output : List Bool) :
    update (stacks input marks output) .input next = stacks next marks output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateMarks (input : List Token) (marks next : List Unit)
    (output : List Bool) :
    update (stacks input marks output) .marks next = stacks input next output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateOutput (input : List Token) (marks : List Unit)
    (output next : List Bool) :
    update (stacks input marks output) .output next = stacks input marks next := by
  funext k
  cases k <;> rfl

private def cfg (p : Option ReadPhase) (input : List Token) (n : ℕ) (out : List Bool) :
    readMachine.Cfg :=
  ⟨p, ready, stacks input (List.replicate n ()) out⟩

private theorem initEq (input : List Token) :
    initList readMachine input = cfg (some .main) input 0 [] := by
  change TM2.Cfg.mk (some ReadPhase.main) ready _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private theorem haltEq (out : List Bool) : haltList readMachine out = cfg none [] 0 out := by
  change TM2.Cfg.mk none ready _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private abbrev runStep : Option readMachine.Cfg → Option readMachine.Cfg :=
  flip bind readMachine.step

private theorem stepCfg (p : ReadPhase) (input : List Token) (n : ℕ) (out : List Bool) :
    runStep (some (cfg (some p) input n out)) =
      some (TM2.stepAux (program p) ready (stacks input (List.replicate n ()) out)) :=
  rfl

/-- Scan a fragment without changing the output stack. -/
private def Scans (p : ReadPhase) (n : ℕ) (q : ReadPhase) (m : ℕ) (tokens : List Token) : Prop :=
  ∀ rest out, runStep^[tokens.length] (some (cfg (some p) (tokens ++ rest) n out)) =
    some (cfg (some q) rest m out)

private theorem scansSingleton {p q : ReadPhase} {n m : ℕ} {tok : Token} :
    Scans p n q m [tok] ↔ ∀ rest out,
      runStep (some (cfg (some p) (tok :: rest) n out)) = some (cfg (some q) rest m out) := by
  simp only [Scans, List.length_singleton, Function.iterate_one, List.singleton_append]

private theorem scansNil (p : ReadPhase) (n : ℕ) : Scans p n p n [] := by
  intro rest out
  rfl

private theorem scansAppend {p q r : ReadPhase} {n m k : ℕ} {u v : List Token}
    (hu : Scans p n q m u) (hv : Scans q m r k v) : Scans p n r k (u ++ v) := by
  intro rest out
  rw [List.length_append, List.append_assoc, Nat.add_comm u.length v.length,
    Function.iterate_add_apply, hu, hv]

private def seeking : ℕ → ReadPhase
  | 0 => .build
  | _ + 1 => .skip

private theorem scanStart (n : ℕ) : Scans .main n (seeking n) n [.start] := by
  rw [scansSingleton]
  intro rest out
  cases n <;> rw [stepCfg] <;> simp [program, onToken, seek, readInput, readMark, stacks,
    advance, cfg, seeking, List.replicate_succ, ready]

private theorem scanSkipTick (n : ℕ) : Scans .skip n .skip n [.tick] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, readInput, stacks, advance, cfg]

private theorem scanSkipSep (n : ℕ) : Scans .skip (n + 1) (seeking n) n [.sep] := by
  rw [scansSingleton]
  intro rest out
  cases n <;> rw [stepCfg] <;> simp [program, onToken, seek, readInput, readMark, stacks,
    advance, cfg, seeking, List.replicate_succ]

private theorem scanBuildTick (n : ℕ) : Scans .build n .build (n + 1) [.tick] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, mark, readInput, stacks, advance, cfg,
    List.replicate_succ]

private theorem scanBuildSep (n : ℕ) : Scans .build n .discard n [.sep] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, readInput, stacks, advance, cfg]

private theorem scanDiscardTick (n : ℕ) : Scans .discard n .discard n [.tick] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, readInput, stacks, advance, cfg]

private theorem scanDiscardSep (n : ℕ) : Scans .discard n .discard n [.sep] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, readInput, stacks, advance, cfg]

private theorem scanStop (n : ℕ) : Scans .discard n .main n [.stop] := by
  rw [scansSingleton]
  intro rest out
  rw [stepCfg]
  simp [program, onToken, readInput, stacks, advance, cfg]

private theorem scanTicks {p : ReadPhase} {n : ℕ} (tick : Scans p n p n [.tick]) (a : ℕ) :
    Scans p n p n (List.replicate a .tick) := by
  induction a with
  | zero => exact scansNil p n
  | succ a ih =>
      simpa only [List.singleton_append, List.replicate_succ] using scansAppend tick ih

private theorem scanBuildTicks (a n : ℕ) :
    Scans .build n .build (a + n) (List.replicate a .tick) := by
  induction a generalizing n with
  | zero => simpa only [Nat.zero_add] using scansNil .build n
  | succ a ih =>
      simpa only [List.singleton_append, List.replicate_succ, Nat.add_succ, Nat.succ_add] using
        scansAppend (scanBuildTick n) (ih (n + 1))

private theorem scanDiscard (xs : List ℕ) (n : ℕ) :
    Scans .discard n .main n (xs.bind entry ++ [.stop]) := by
  induction xs with
  | nil => exact scanStop n
  | cons a xs ih =>
      simpa only [List.cons_bind, entry, List.append_assoc] using
        scansAppend (scansAppend (scanTicks (scanDiscardTick n) a) (scanDiscardSep n)) ih

private theorem scanSelection {xs : List ℕ} {s a : ℕ} (h : xs.get? s = some a) :
    Scans (seeking s) s .main a (xs.bind entry ++ [.stop]) := by
  induction xs generalizing s with
  | nil => simp at h
  | cons x xs ih =>
      cases s with
      | zero =>
          have hx : x = a := Option.some.inj h
          subst x
          simpa only [List.cons_bind, entry, List.append_assoc] using
            scansAppend (scansAppend (scanBuildTicks a 0) (scanBuildSep a))
              (scanDiscard xs a)
      | succ s =>
          simpa only [List.cons_bind, entry, List.append_assoc] using
            scansAppend (scansAppend (scanTicks (scanSkipTick (s + 1)) x) (scanSkipSep s)) (ih h)

private theorem scanTable {xs : List ℕ} {s a : ℕ} (h : xs.get? s = some a) :
    Scans .main s .main a (encodeOp (.table xs)) := by
  exact scansAppend (u := [.start]) (v := xs.bind entry ++ [.stop]) (scanStart s)
    (scanSelection h)

private theorem scanAdd (b : Bool) (n : ℕ) :
    Scans .main n .main (n + b.toNat) (encodeOp (.add b)) := by
  cases b <;> rw [encodeOp, scansSingleton] <;> intro rest out <;> rw [stepCfg] <;>
    simp [program, onToken, readInput, stacks, advance, mark, cfg, List.replicate_succ]

private theorem stepEmit (b : Bool) (rest : List Token) (out : List Bool) :
    runStep (some (cfg (some .main) (.emit :: rest) b.toNat out)) =
      some (cfg (some .main) rest 0 (b :: out)) := by
  cases b <;> rw [stepCfg] <;> simp [program, onToken, readInput, readMark, stacks, advance, cfg]

private theorem stepEnd (out : List Bool) :
    runStep (some (cfg (some .main) [] 0 out)) = some (haltList readMachine out) := by
  rw [haltEq, stepCfg]
  simp [program, onToken, readInput, stacks, finish, cfg]

private theorem codeCons (op : Op) (ops : List Op) :
    code (op :: ops) = encodeOp op ++ code ops := rfl

private theorem runFragment {n m : ℕ} {tokens rest : List Token} (out : List Bool)
    (h : Scans .main n .main m tokens) :
    runStep^[(tokens ++ rest).length + 1] (some (cfg (some .main) (tokens ++ rest) n out)) =
      runStep^[rest.length + 1] (some (cfg (some .main) rest m out)) := by
  rw [List.length_append,
    show tokens.length + rest.length + 1 = (rest.length + 1) + tokens.length by omega,
    Function.iterate_add_apply, h]

private theorem runCode {ops : List Op} {s : ℕ} {bs : List Bool}
    (hr : Runs ops s bs) (out : List Bool) :
    runStep^[(code ops).length + 1] (some (cfg (some .main) (code ops) s out)) =
      some (haltList readMachine (bs.reverse ++ out)) := by
  induction hr generalizing out with
  | nil => exact stepEnd out
  | @add b ops s bs _ ih =>
      rw [codeCons, runFragment out (scanAdd b s)]
      exact ih out
  | @table xs ops s a bs hget _ ih =>
      rw [codeCons, runFragment out (scanTable hget)]
      exact ih out
  | @emit b ops bs _ ih =>
      rw [codeCons]
      change runStep^[((code ops).length + 1) + 1]
        (some (cfg (some .main) (.emit :: code ops) b.toNat out)) = _
      rw [Function.iterate_succ_apply, stepEmit]
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: out)

/-- A successful program takes one step per input token and one step to halt. -/
def readMachine_outputs {ops : List Op} {bs : List Bool} (hr : Runs ops 0 bs) :
    Turing.TM2OutputsInTime readMachine (code ops) (some bs.reverse) ((code ops).length + 1) := by
  refine ⟨⟨(code ops).length + 1, ?_⟩, le_rfl⟩
  change runStep^[(code ops).length + 1] (some (initList readMachine (code ops))) =
    some (haltList readMachine bs.reverse)
  rw [initEq]
  simpa only [List.append_nil] using runCode hr []

#print axioms readMachine
#print axioms readMachineStackFintype
#print axioms readMachine_outputs

end Andreev.Bit
