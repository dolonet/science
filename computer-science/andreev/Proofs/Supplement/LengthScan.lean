import Mathlib.Computability.TMComputable

namespace Andreev.Bit

open Turing
open Function

private inductive Stack
  | input | marks | output
  deriving DecidableEq

private instance : Fintype Stack :=
  Fintype.ofList [.input, .marks, .output] (by intro k; cases k <;> simp)

private inductive Phase
  | header | compare
  deriving DecidableEq

private instance : Fintype Phase :=
  Fintype.ofList [.header, .compare] (by intro phase; cases phase <;> simp)

private structure Register where
  matched : Bool
  nextInput : Option Bool
  hasMark : Bool

private instance : Fintype Register :=
  Fintype.ofEquiv (Bool × Option Bool × Bool)
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun r => (r.matched, r.nextInput, r.hasMark)
      left_inv := by rintro ⟨matched, nextInput, hasMark⟩; rfl
      right_inv := by rintro ⟨matched, nextInput, hasMark⟩; rfl }

private def ready (matched : Bool) : Register := ⟨matched, none, false⟩

private abbrev Alphabet (_ : Stack) := Bool
private abbrev Program := TM2.Stmt Alphabet Phase Register

private def readInput (r : Register) (bit : Option Bool) : Register :=
  { r with nextInput := bit }

private def readMark (r : Register) (bit : Option Bool) : Register :=
  { r with hasMark := bit.isSome }

private def program : Phase → Program
  | .header =>
      .pop .input readInput
        (.branch (fun r => r.nextInput == some true)
          (.push .marks (fun _ => true)
            (.load (fun _ => ready true) (.goto (fun _ => .header))))
          (.load (fun r => ready r.nextInput.isSome) (.goto (fun _ => .compare))))
  | .compare =>
      .pop .input readInput
        (.pop .marks readMark
          (.branch (fun r => r.nextInput.isSome || r.hasMark)
            (.load (fun r => ready (r.matched && (r.nextInput.isSome == r.hasMark)))
              (.goto (fun _ => .compare)))
            (.push .output (fun r => r.matched) (.load (fun _ => ready true) .halt))))

/-- Scan a unary length header, then consume one mark per payload bit.
A missing separator or a mismatch produces a singleton false output. -/
def lengthScan : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Phase
  main := .header
  σ := Register
  initialState := ready true
  m := program

/-- All three stack alphabets of the length scanner are finite. -/
def lengthScanStackFintype (k : lengthScan.K) : Fintype (lengthScan.Γ k) :=
  inferInstanceAs (Fintype Bool)

private def stacks (input marks output : List Bool) : (k : Stack) → List (Alphabet k)
  | .input => input
  | .marks => marks
  | .output => output

private theorem updateInput (input marks output next : List Bool) :
    update (stacks input marks output) .input next = stacks next marks output := by
  funext k
  cases k <;> rfl

private theorem updateMarks (input marks output next : List Bool) :
    update (stacks input marks output) .marks next = stacks input next output := by
  funext k
  cases k <;> rfl

private theorem updateOutput (input marks output next : List Bool) :
    update (stacks input marks output) .output next = stacks input marks next := by
  funext k
  cases k <;> rfl

private def headerCfg (input : List Bool) (n : ℕ) : lengthScan.Cfg :=
  ⟨some .header, ready true, stacks input (List.replicate n true) []⟩

private def compareCfg (input : List Bool) (n : ℕ) (matched : Bool) : lengthScan.Cfg :=
  ⟨some .compare, ready matched, stacks input (List.replicate n true) []⟩

private def finalCfg (answer : Bool) : lengthScan.Cfg :=
  ⟨none, ready true, stacks [] [] [answer]⟩

private theorem initEq (input : List Bool) :
    initList lengthScan input = headerCfg input 0 := by
  change TM2.Cfg.mk (some Phase.header) (ready true) _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private theorem haltEq (answer : Bool) :
    haltList lengthScan [answer] = finalCfg answer := by
  change TM2.Cfg.mk none (ready true) _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private abbrev runStep : Option lengthScan.Cfg → Option lengthScan.Cfg :=
  flip bind lengthScan.step

private theorem stepHeaderTrue (input : List Bool) (n : ℕ) :
    runStep (some (headerCfg (true :: input) n)) = some (headerCfg input (n + 1)) := by
  change some (TM2.stepAux (program .header) (ready true)
    (stacks (true :: input) (List.replicate n true) [])) = _
  simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, updateInput,
    updateMarks, headerCfg, List.replicate_succ]
  rfl

private theorem stepHeaderFalse (input : List Bool) (n : ℕ) :
    runStep (some (headerCfg (false :: input) n)) = some (compareCfg input n true) := by
  change some (TM2.stepAux (program .header) (ready true)
    (stacks (false :: input) (List.replicate n true) [])) = _
  simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, updateInput,
    compareCfg]
  rfl

private theorem stepHeaderEmpty (n : ℕ) :
    runStep (some (headerCfg [] n)) = some (compareCfg [] n false) := by
  change some (TM2.stepAux (program .header) (ready true)
    (stacks [] (List.replicate n true) [])) = _
  simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, updateInput,
    compareCfg]
  rfl

private theorem stepCompareBoth (bit : Bool) (input : List Bool) (n : ℕ) (matched : Bool) :
    runStep (some (compareCfg (bit :: input) (n + 1) matched)) =
      some (compareCfg input n matched) := by
  change some (TM2.stepAux (program .compare) (ready matched)
    (stacks (bit :: input) (List.replicate (n + 1) true) [])) = _
  cases matched <;>
    simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, readMark,
      List.replicate_succ, updateInput, updateMarks, compareCfg] <;> rfl

private theorem stepCompareInput (bit : Bool) (input : List Bool) (matched : Bool) :
    runStep (some (compareCfg (bit :: input) 0 matched)) =
      some (compareCfg input 0 false) := by
  change some (TM2.stepAux (program .compare) (ready matched)
    (stacks (bit :: input) [] [])) = _
  cases matched <;>
    simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, readMark,
      updateInput, updateMarks, compareCfg] <;> rfl

private theorem stepCompareMark (n : ℕ) (matched : Bool) :
    runStep (some (compareCfg [] (n + 1) matched)) = some (compareCfg [] n false) := by
  change some (TM2.stepAux (program .compare) (ready matched)
    (stacks [] (List.replicate (n + 1) true) [])) = _
  cases matched <;>
    simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, readMark,
      List.replicate_succ, updateInput, updateMarks, compareCfg] <;> rfl

private theorem stepCompareDone (matched : Bool) :
    runStep (some (compareCfg [] 0 matched)) = some (finalCfg matched) := by
  change some (TM2.stepAux (program .compare) (ready matched) (stacks [] [] [])) = _
  simp only [program, TM2.stepAux, stacks, List.head?, List.tail, readInput, readMark,
    updateInput, updateMarks, updateOutput, finalCfg]
  rfl

private theorem runHeader (n m : ℕ) (rest : List Bool) :
    runStep^[n] (some (headerCfg (List.replicate n true ++ rest) m)) =
      some (headerCfg rest (n + m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply,
        stepHeaderTrue, ih, Nat.add_succ, Nat.succ_add]

private theorem runCompare (input : List Bool) (n : ℕ) (matched : Bool) :
    runStep^[max n input.length + 1] (some (compareCfg input n matched)) =
      some (finalCfg (matched && decide (input.length = n))) := by
  cases n with
  | zero =>
      cases input with
      | nil =>
          simpa using stepCompareDone matched
      | cons bit input =>
          simpa only [List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
            stepCompareInput, Bool.false_and, Nat.succ_ne_zero, decide_False, Bool.and_false]
            using runCompare input 0 false
  | succ n =>
      cases input with
      | nil =>
          simpa only [List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
            stepCompareMark, Bool.false_and, Nat.zero_ne_add_one, decide_False, Bool.and_false]
            using runCompare [] n false
      | cons bit input =>
          simpa only [List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
            stepCompareBoth, Nat.succ.injEq] using runCompare input n matched
termination_by n + input.length
decreasing_by all_goals simp_wf; omega

/-- The scan takes one step per header bit, one step for the separator, and
one step per aligned pair of positions up to the longer of the payload and
the mark stack. One final step emits the answer and halts with empty work stacks. -/
def lengthScan_outputs (n : ℕ) (payload : List Bool) :
    TM2OutputsInTime lengthScan (List.replicate n true ++ [false] ++ payload)
      (some [decide (payload.length = n)]) (n + max n payload.length + 2) := by
  refine ⟨⟨(max n payload.length + 1 + 1) + n, ?_⟩, by dsimp; omega⟩
  change runStep^[(max n payload.length + 1 + 1) + n]
    (some (initList lengthScan (List.replicate n true ++ [false] ++ payload))) =
      some (haltList lengthScan [decide (payload.length = n)])
  rw [initEq, List.append_assoc, Function.iterate_add_apply, runHeader]
  change runStep^[(max n payload.length + 1) + 1]
    (some (headerCfg (false :: payload) n)) = _
  rw [Function.iterate_succ_apply, stepHeaderFalse, runCompare, haltEq, Bool.true_and]

/-- The scan takes at most twice the sum of the header length, payload length, and one. -/
def lengthScan_outputs_linear (n : ℕ) (payload : List Bool) :
    TM2OutputsInTime lengthScan (List.replicate n true ++ [false] ++ payload)
      (some [decide (payload.length = n)]) (2 * (n + payload.length + 1)) :=
  let run := lengthScan_outputs n payload
  ⟨run.toEvalsTo, by have := run.steps_le_m; omega⟩

private def runMissingSeparator (n : ℕ) :
    TM2OutputsInTime lengthScan (List.replicate n true) (some [false]) (2 * (n + 1)) := by
  refine ⟨⟨(n + 1 + 1) + n, ?_⟩, by dsimp; omega⟩
  change runStep^[(n + 1 + 1) + n] (some (initList lengthScan (List.replicate n true))) =
    some (haltList lengthScan [false])
  rw [initEq, Function.iterate_add_apply, ← List.append_nil (List.replicate n true),
    runHeader, Nat.add_zero, Function.iterate_succ_apply, stepHeaderEmpty, haltEq]
  simpa only [List.length_nil, Nat.max_zero, Bool.false_and] using runCompare [] n false

private theorem eqReplicateOfNoSeparator (input : List Bool) (h : false ∉ input) :
    input = List.replicate input.length true := by
  induction input with
  | nil => rfl
  | cons bit input ih =>
      cases bit with
      | false => exact (h (by simp)).elim
      | true =>
          rw [List.length_cons, List.replicate_succ, ← ih (fun hmem => h (by simp [hmem]))]

/-- Every input without a separator, including the empty input, is rejected in linear time. -/
def lengthScan_no_separator (input : List Bool) (h : false ∉ input) :
    TM2OutputsInTime lengthScan input (some [false]) (2 * (input.length + 1)) := by
  rw [eqReplicateOfNoSeparator input h, List.length_replicate]
  exact runMissingSeparator input.length

#print axioms lengthScan
#print axioms lengthScanStackFintype
#print axioms lengthScan_outputs
#print axioms lengthScan_outputs_linear
#print axioms lengthScan_no_separator

end Andreev.Bit
