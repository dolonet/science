import MachinePipe

/-!
# Sequential finite transducers in FinTM2

`streamEval s δ φ` emits the successive transition blocks in input order,
followed by the final block. Given finite alphabets and finite states,
`streamMachine s δ φ` reads an input list and returns the reverse of that output.
The input and output stack alphabets are definitionally the supplied types.
`streamMachineStackFintype` gives finiteness of both alphabets.
`streamMachine_outputs` certifies the run to `haltList` within `2 * (length + 1)`
steps. The exact run takes one startup step, one step per input symbol, and one
finalization step. The block associated to each label is a fixed finite statement.
-/

namespace Andreev.Bit

open Turing Function

/-- Concatenate the transition blocks, then append the final state's block. -/
def streamEval {A B S : Type} (s : S) (δ : S → A → S × List B)
    (φ : S → List B) : List A → List B
  | [] => φ s
  | x :: xs => (δ s x).2 ++ streamEval (δ s x).1 δ φ xs

private inductive StreamStack
  | input | output
  deriving DecidableEq

private instance : Fintype StreamStack :=
  ⟨{.input, .output}, by intro k; cases k <;> simp⟩

private def StreamAlphabet (A B : Type) : StreamStack → Type
  | .input => A
  | .output => B

-- The startup label is `none`. Every subsequent label determines a fixed
-- state and the input symbol just popped, or marks end of input.
private abbrev StreamLabel (A S : Type) := Option (S × Option A)

private abbrev StreamStmt (A B S : Type) :=
  TM2.Stmt (StreamAlphabet A B) (StreamLabel A S) (Option A)

private def readNext {A B S : Type} (s : S) : StreamStmt A B S :=
  .pop .input (fun _ x => x) (.goto fun x => some (s, x))

private def emitBlock {A B S : Type} : List B → StreamStmt A B S → StreamStmt A B S
  | [], next => next
  | b :: bs, next => .push .output (fun _ => b) (emitBlock bs next)

private def streamProgram {A B S : Type} (s : S) (δ : S → A → S × List B)
    (φ : S → List B) : StreamLabel A S → StreamStmt A B S
  | none => readNext s
  | some (t, none) => emitBlock (φ t) (.load (fun _ => none) .halt)
  | some (t, some a) => emitBlock (δ t a).2 (readNext (δ t a).1)

/-- The finite label set lets each output block be compiled into its own statement. -/
def streamMachine {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    (s : S) (δ : S → A → S × List B) (φ : S → List B) : FinTM2 where
  K := StreamStack
  k₀ := .input
  k₁ := .output
  Γ := StreamAlphabet A B
  Λ := StreamLabel A S
  main := none
  σ := Option A
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := streamProgram s δ φ

/-- Both stacks of the stream machine use finite alphabets. -/
def streamMachineStackFintype {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    (s : S) (δ : S → A → S × List B) (φ : S → List B)
    (k : (streamMachine s δ φ).K) : Fintype ((streamMachine s δ φ).Γ k) :=
  match k with
  | .input => inferInstanceAs (Fintype A)
  | .output => inferInstanceAs (Fintype B)

private def streamStacks {A B : Type} (input : List A) (out : List B) :
    (k : StreamStack) → List (StreamAlphabet A B k)
  | .input => input
  | .output => out

@[local simp] private theorem streamUpdateInput {A B : Type}
    (input next : List A) (out : List B) :
    update (streamStacks input out) .input next = streamStacks next out := by
  funext k
  cases k <;> rfl

@[local simp] private theorem streamUpdateOutput {A B : Type}
    (input : List A) (out next : List B) :
    update (streamStacks input out) .output next = streamStacks input next := by
  funext k
  cases k <;> rfl

private theorem emitBlock_stepAux {A B S : Type} (bs : List B) (next : StreamStmt A B S)
    (v : Option A) (input : List A) (out : List B) :
    TM2.stepAux (emitBlock bs next) v (streamStacks input out) =
      TM2.stepAux next v (streamStacks input (bs.reverse ++ out)) := by
  induction bs generalizing out with
  | nil => rfl
  | cons b bs ih =>
    simpa [emitBlock, streamStacks, List.reverse_cons, List.append_assoc] using ih (b :: out)

section

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
variable (s : S) (δ : S → A → S × List B) (φ : S → List B)

private abbrev streamStep : Option (streamMachine s δ φ).Cfg → Option (streamMachine s δ φ).Cfg :=
  flip bind (streamMachine s δ φ).step

private def streamCfg (t : S) (xs : List A) (out : List B) : (streamMachine s δ φ).Cfg :=
  ⟨some (some (t, xs.head?)), xs.head?, streamStacks xs.tail out⟩

private theorem streamInit (xs : List A) :
    streamStep s δ φ (some (initList (streamMachine s δ φ) xs)) =
      some (streamCfg s δ φ s xs []) := by
  have stacks : (initList (streamMachine s δ φ) xs).stk = streamStacks xs [] := by
    funext k
    cases k <;> rfl
  change some (TM2.stepAux (readNext s) none (initList (streamMachine s δ φ) xs).stk) = _
  rw [stacks]
  simp [streamCfg, streamStacks, readNext]

private theorem streamStepCons (t : S) (x : A) (xs : List A) (out : List B) :
    streamStep s δ φ (some (streamCfg s δ φ t (x :: xs) out)) =
      some (streamCfg s δ φ (δ t x).1 xs ((δ t x).2.reverse ++ out)) := by
  change some (TM2.stepAux (emitBlock (δ t x).2 (readNext (δ t x).1))
    (some x) (streamStacks xs out)) = _
  rw [emitBlock_stepAux]
  simp [streamCfg, streamStacks, readNext]

private theorem streamStepNil (t : S) (out : List B) :
    streamStep s δ φ (some (streamCfg s δ φ t [] out)) =
      some (haltList (streamMachine s δ φ) ((φ t).reverse ++ out)) := by
  have stacks : (haltList (streamMachine s δ φ) ((φ t).reverse ++ out)).stk =
      streamStacks [] ((φ t).reverse ++ out) := by
    funext k
    cases k <;> rfl
  change some (TM2.stepAux (emitBlock (φ t) (.load (fun _ => none) .halt))
    none (streamStacks [] out)) = _
  rw [emitBlock_stepAux]
  change some (TM2.Cfg.mk none none (streamStacks [] ((φ t).reverse ++ out))) = _
  rw [← stacks]
  rfl

private theorem streamRun (t : S) (xs : List A) (out : List B) :
    (streamStep s δ φ)^[xs.length + 1] (some (streamCfg s δ φ t xs out)) =
      some (haltList (streamMachine s δ φ) ((streamEval t δ φ xs).reverse ++ out)) := by
  induction xs generalizing t out with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, iterate_one, streamEval] using
      streamStepNil s δ φ t out
  | cons x xs ih =>
    rw [List.length_cons, iterate_succ_apply, streamStepCons]
    simpa only [streamEval, List.reverse_append, List.append_assoc] using
      ih (δ t x).1 ((δ t x).2.reverse ++ out)

/-- A run emits the reversed transducer output and clears its input and register. -/
def streamMachine_outputs (xs : List A) :
    TM2OutputsInTime (streamMachine s δ φ) xs (some (streamEval s δ φ xs).reverse)
      (2 * (xs.length + 1)) := by
  refine ⟨⟨xs.length + 2, ?_⟩, ?_⟩
  · change (streamStep s δ φ)^[xs.length + 1 + 1]
      (some (initList (streamMachine s δ φ) xs)) =
        some (haltList (streamMachine s δ φ) (streamEval s δ φ xs).reverse)
    rw [iterate_succ_apply, streamInit, streamRun, List.append_nil]
  · change xs.length + 2 ≤ 2 * (xs.length + 1)
    rw [two_mul]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le xs.length)) (xs.length + 1)

end

#print axioms streamEval
#print axioms streamMachine
#print axioms streamMachineStackFintype
#print axioms streamMachine_outputs

end Andreev.Bit
