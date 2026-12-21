import CopyStream
import Mathlib.Computability.TMComputable

namespace Andreev.Bit

open Turing Function

private inductive CopyStack
  | input | bits | saved | output
  deriving DecidableEq

private instance : Fintype CopyStack :=
  Fintype.ofList [.input, .bits, .saved, .output] (by
    intro k
    cases k <;> simp)

private inductive CopyPhase
  | loadBits | request | restore | clearBits
  deriving DecidableEq

private instance : Fintype CopyPhase :=
  Fintype.ofList [.loadBits, .request, .restore, .clearBits] (by
    intro p
    cases p <;> simp)

private abbrev CopyRegister := Option Glyph × Option Bool

private def copyReady : CopyRegister := (none, none)

private def CopyAlphabet : CopyStack → Type
  | .input => Glyph
  | .bits => Bool
  | .saved => Bool
  | .output => Token

private abbrev CopyStmt := TM2.Stmt CopyAlphabet CopyPhase CopyRegister

private def copyReadGlyph (r : CopyRegister) (g : Option Glyph) : CopyRegister := (g, r.2)

private def copyReadBit (r : CopyRegister) (b : Option Bool) : CopyRegister := (r.1, b)

private def copyIsBit : CopyRegister → Bool
  | (some (.bit _), _) => true
  | _ => false

private def copyGlyphBit : CopyRegister → Bool
  | (some (.bit b), _) => b
  | _ => false

private def copyIsFixed : CopyRegister → Bool
  | (some (.fixed _), _) => true
  | _ => false

private def copyFixed : CopyRegister → Token
  | (some (.fixed t), _) => t
  | _ => .nop

private def copyGoto (p : CopyPhase) : CopyStmt :=
  .load (fun _ => copyReady) (.goto (fun _ => p))

private def copyStop : CopyStmt := .load (fun _ => copyReady) .halt

private def copyProgram : CopyPhase → CopyStmt
  | .loadBits => .pop .input copyReadGlyph <|
      .branch copyIsBit (.push .bits copyGlyphBit (copyGoto .loadBits))
        (.branch (fun r => r.1 == some .split) (copyGoto .request) copyStop)
  | .request => .pop .input copyReadGlyph <|
      .branch copyIsFixed (.push .output copyFixed (copyGoto .request)) <|
        .branch (fun r => r.1 == some .advance)
          (.pop .bits copyReadBit <|
            .branch (fun r => r.2.isSome)
              (.push .saved (fun r => r.2.getD false) (copyGoto .request)) copyStop) <|
          .branch (fun r => r.1 == some .fetch)
            (.peek .bits copyReadBit <|
              .push .output (fun r => if r.2.getD false then .inc else .nop)
                (copyGoto .restore))
            (copyGoto .clearBits)
  | .restore => .pop .saved copyReadBit <|
      .branch (fun r => r.2.isSome)
        (.push .bits (fun r => r.2.getD false) (copyGoto .restore)) (copyGoto .request)
  | .clearBits => .pop .bits copyReadBit <|
      .branch (fun r => r.2.isSome) (copyGoto .clearBits) copyStop

private def copyGlyphFintype : Fintype Glyph :=
  ⟨{.bit false, .bit true, .split, .advance, .fetch} ∪ Finset.univ.image Glyph.fixed, by
    intro g
    cases g with
    | bit b => cases b <;> simp
    | fixed t => simp
    | _ => simp⟩

/-- Load the reversed bit prefix, then substitute each request by one token.
The saved stack keeps preceding bits during a lookup. -/
def copyMachine : FinTM2 where
  K := CopyStack
  k₀ := .input
  k₁ := .output
  Γ := CopyAlphabet
  Λ := CopyPhase
  main := .loadBits
  σ := CopyRegister
  initialState := copyReady
  σFin := by
    letI : Fintype Glyph := copyGlyphFintype
    infer_instance
  Γk₀Fin := copyGlyphFintype
  m := copyProgram

/-- Each stack uses a fixed finite alphabet. -/
def copyMachineStackFintype (k : copyMachine.K) : Fintype (copyMachine.Γ k) :=
  match k with
  | .input => copyGlyphFintype
  | .bits => inferInstanceAs (Fintype Bool)
  | .saved => inferInstanceAs (Fintype Bool)
  | .output => inferInstanceAs (Fintype Token)

private def copyStacks (input : List Glyph) (bits saved : List Bool) (out : List Token) :
    (k : CopyStack) → List (CopyAlphabet k)
  | .input => input
  | .bits => bits
  | .saved => saved
  | .output => out

@[local simp] private theorem copyUpdateInput (input next : List Glyph) (bits saved : List Bool)
    (out : List Token) :
    update (copyStacks input bits saved out) .input next = copyStacks next bits saved out := by
  funext k
  cases k <;> rfl

@[local simp] private theorem copyUpdateBits (input : List Glyph) (bits next saved : List Bool)
    (out : List Token) :
    update (copyStacks input bits saved out) .bits next = copyStacks input next saved out := by
  funext k
  cases k <;> rfl

@[local simp] private theorem copyUpdateSaved (input : List Glyph) (bits saved next : List Bool)
    (out : List Token) :
    update (copyStacks input bits saved out) .saved next = copyStacks input bits next out := by
  funext k
  cases k <;> rfl

@[local simp] private theorem copyUpdateOutput (input : List Glyph) (bits saved : List Bool)
    (out next : List Token) :
    update (copyStacks input bits saved out) .output next = copyStacks input bits saved next := by
  funext k
  cases k <;> rfl

private def copyCfg (p : Option CopyPhase) (input : List Glyph) (bits saved : List Bool)
    (out : List Token) : copyMachine.Cfg :=
  ⟨p, copyReady, copyStacks input bits saved out⟩

private theorem copyInit (input : List Glyph) :
    initList copyMachine input = copyCfg (some .loadBits) input [] [] [] := by
  change TM2.Cfg.mk (some CopyPhase.loadBits) copyReady _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private theorem copyHalt (out : List Token) :
    haltList copyMachine out = copyCfg none [] [] [] out := by
  change TM2.Cfg.mk none copyReady _ = TM2.Cfg.mk _ _ _
  congr
  funext k
  cases k <;> rfl

private abbrev copyStep : Option copyMachine.Cfg → Option copyMachine.Cfg :=
  flip bind copyMachine.step

private theorem copyStepCfg (p : CopyPhase) (input : List Glyph) (bits saved : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some p) input bits saved out)) =
      some (TM2.stepAux (copyProgram p) copyReady (copyStacks input bits saved out)) := rfl

private theorem copyStepLoad (b : Bool) (input : List Glyph) (bits : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some .loadBits) (.bit b :: input) bits [] out)) =
      some (copyCfg (some .loadBits) input (b :: bits) [] out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyIsBit, copyGlyphBit, copyGoto, copyCfg, copyStacks]

private theorem copyStepSplit (input : List Glyph) (bits : List Bool) (out : List Token) :
    copyStep (some (copyCfg (some .loadBits) (.split :: input) bits [] out)) =
      some (copyCfg (some .request) input bits [] out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyIsBit, copyGoto, copyCfg, copyStacks]

private theorem copyStepFixed (t : Token) (input : List Glyph) (bits : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some .request) (.fixed t :: input) bits [] out)) =
      some (copyCfg (some .request) input bits [] (t :: out)) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyIsFixed, copyFixed, copyGoto, copyCfg, copyStacks]

private theorem copyStepAdvance (b : Bool) (input : List Glyph) (bits saved : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some .request) (.advance :: input) (b :: bits) saved out)) =
      some (copyCfg (some .request) input bits (b :: saved) out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyReadBit, copyIsFixed, copyGoto, copyCfg, copyStacks]

private theorem copyStepFetch (b : Bool) (input : List Glyph) (bits saved : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some .request) (.fetch :: input) (b :: bits) saved out)) =
      some (copyCfg (some .restore) input (b :: bits) saved
        ((if b then .inc else .nop) :: out)) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyReadBit, copyIsFixed, copyGoto, copyCfg, copyStacks]
  rfl

private theorem copyStepRestore (b : Bool) (input : List Glyph) (bits saved : List Bool)
    (out : List Token) :
    copyStep (some (copyCfg (some .restore) input bits (b :: saved) out)) =
      some (copyCfg (some .restore) input (b :: bits) saved out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadBit, copyGoto, copyCfg, copyStacks]

private theorem copyStepRestored (input : List Glyph) (bits : List Bool) (out : List Token) :
    copyStep (some (copyCfg (some .restore) input bits [] out)) =
      some (copyCfg (some .request) input bits [] out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadBit, copyGoto, copyCfg, copyStacks]

private theorem copyStepEndRequests (bits : List Bool) (out : List Token) :
    copyStep (some (copyCfg (some .request) [] bits [] out)) =
      some (copyCfg (some .clearBits) [] bits [] out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadGlyph, copyIsFixed, copyGoto, copyCfg, copyStacks]
  rfl

private theorem copyStepClear (b : Bool) (bits : List Bool) (out : List Token) :
    copyStep (some (copyCfg (some .clearBits) [] (b :: bits) [] out)) =
      some (copyCfg (some .clearBits) [] bits [] out) := by
  rw [copyStepCfg]
  simp [copyProgram, copyReadBit, copyGoto, copyCfg, copyStacks]

private theorem copyStepHalt (out : List Token) :
    copyStep (some (copyCfg (some .clearBits) [] [] [] out)) =
      some (haltList copyMachine out) := by
  rw [copyHalt, copyStepCfg]
  simp [copyProgram, copyReadBit, copyStop, copyCfg, copyStacks]

private theorem copyLoad (header bits : List Bool) (input : List Glyph) (out : List Token) :
    copyStep^[header.length + 1] (some (copyCfg (some .loadBits)
      (header.map Glyph.bit ++ .split :: input) bits [] out)) =
      some (copyCfg (some .request) input (header.reverse ++ bits) [] out) := by
  induction header generalizing bits with
  | nil => simpa only [List.length_nil, Nat.zero_add, iterate_one, List.map_nil,
      List.nil_append, List.reverse_nil] using copyStepSplit input bits out
  | cons b header ih =>
      rw [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append, copyStepLoad]
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: bits)

private theorem copyRestore (saved bits : List Bool) (input : List Glyph) (out : List Token) :
    copyStep^[saved.length + 1] (some (copyCfg (some .restore) input bits saved out)) =
      some (copyCfg (some .request) input (saved.reverse ++ bits) [] out) := by
  induction saved generalizing bits with
  | nil => simpa only [List.length_nil, Nat.zero_add, iterate_one,
      List.reverse_nil, List.nil_append] using copyStepRestored input bits out
  | cons b saved ih =>
      rw [List.length_cons, iterate_succ_apply, copyStepRestore]
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (b :: bits)

/-- Advance through the remaining bits, emit the selected token and restore
the saved prefix. -/
private theorem copyLookup (j : ℕ) (bits saved : List Bool) (hj : j < bits.length)
    (input : List Glyph) (out : List Token) :
    copyStep^[2 * j + saved.length + 2] (some (copyCfg (some .request)
      (requestCode (.inr j) ++ input) bits saved out)) =
      some (copyCfg (some .request) input (saved.reverse ++ bits) []
        (fetchToken bits (.inr j) :: out)) := by
  induction j generalizing bits saved with
  | zero =>
      cases bits with
      | nil => simp at hj
      | cons b bits =>
          rw [show 2 * 0 + saved.length + 2 = (saved.length + 1) + 1 by omega]
          change copyStep^[(saved.length + 1) + 1] (some (copyCfg (some .request)
            (.fetch :: input) (b :: bits) saved out)) = _
          rw [iterate_succ_apply, copyStepFetch, copyRestore]
          cases b <;> rfl
  | succ j ih =>
      cases bits with
      | nil => simp at hj
      | cons b bits =>
          have hj' : j < bits.length := Nat.lt_of_succ_lt_succ hj
          rw [show 2 * (j + 1) + saved.length + 2 =
            (2 * j + (b :: saved).length + 2) + 1 by
              simp only [List.length_cons]
              omega]
          simp only [requestCode, List.replicate_succ, List.cons_append]
          rw [iterate_succ_apply, copyStepAdvance]
          simpa only [requestCode, List.reverse_cons, List.append_assoc, List.singleton_append,
            fetchToken, List.get?_cons_succ] using ih bits (b :: saved) hj'

private def copyRequestSteps : Request → ℕ
  | .inl _ => 1
  | .inr j => 2 * j + 2

private theorem copyRunRequest (q : Request) (bits : List Bool) (h : inRange bits [q])
    (input : List Glyph) (out : List Token) :
    copyStep^[copyRequestSteps q] (some (copyCfg (some .request)
      (requestCode q ++ input) bits [] out)) =
      some (copyCfg (some .request) input bits [] (fetchToken bits q :: out)) := by
  cases q with
  | inl t =>
      simpa only [copyRequestSteps, iterate_one, requestCode, List.singleton_append,
        fetchToken] using copyStepFixed t input bits out
  | inr j =>
      simpa only [copyRequestSteps, List.length_nil, Nat.add_zero, List.reverse_nil,
        List.nil_append] using copyLookup j bits [] (h j (List.mem_cons_self _ _)) input out

private theorem copyClear (bits : List Bool) (out : List Token) :
    copyStep^[bits.length + 1] (some (copyCfg (some .clearBits) [] bits [] out)) =
      some (haltList copyMachine out) := by
  induction bits with
  | nil => simpa only [List.length_nil, Nat.zero_add, iterate_one] using copyStepHalt out
  | cons b bits ih =>
      rw [List.length_cons, iterate_succ_apply, copyStepClear]
      exact ih

private def copyRequestsSteps (qs : List Request) : ℕ := (qs.map copyRequestSteps).sum

private theorem copyRunRequests (bits : List Bool) (qs : List Request) (h : inRange bits qs)
    (out : List Token) :
    copyStep^[copyRequestsSteps qs + bits.length + 2]
      (some (copyCfg (some .request) (qs.bind requestCode) bits [] out)) =
      some (haltList copyMachine ((qs.map (fetchToken bits)).reverse ++ out)) := by
  induction qs generalizing out with
  | nil =>
      simp only [copyRequestsSteps, List.map_nil, List.sum_nil, Nat.zero_add]
      change copyStep^[(bits.length + 1) + 1] (some (copyCfg (some .request) [] bits [] out)) =
        some (haltList copyMachine out)
      rw [iterate_succ_apply, copyStepEndRequests, copyClear]
  | cons q qs ih =>
      have hq : inRange bits [q] := by
        intro j hj
        exact h j (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hj)))
      have hs : inRange bits qs := fun j hj => h j (List.mem_cons_of_mem q hj)
      rw [show copyRequestsSteps (q :: qs) + bits.length + 2 =
        (copyRequestsSteps qs + bits.length + 2) + copyRequestSteps q by
          simp only [copyRequestsSteps, List.map_cons, List.sum_cons]
          omega]
      rw [List.cons_bind, iterate_add_apply, copyRunRequest q bits hq, ih hs]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem copyRequestsBound (qs : List Request) :
    copyRequestsSteps qs ≤ 2 * (qs.bind requestCode).length := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
      have hq : copyRequestSteps q ≤ 2 * (requestCode q).length := by
        cases q with
        | inl t => simp [copyRequestSteps, requestCode]
        | inr j =>
            simp only [copyRequestSteps, requestCode, List.length_append, List.length_replicate,
              List.length_singleton]
            omega
      simp only [copyRequestsSteps, List.map_cons, List.sum_cons, List.cons_bind,
        List.length_append] at *
      omega

/-- A valid request stream produces the requested tokens in reverse order.
Each advance is charged once during lookup and once during restoration. -/
def copy_outputs (bits : List Bool) (qs : List Request) (h : inRange bits qs) :
    TM2OutputsInTime copyMachine (inputStream bits qs) (some (qs.map (fetchToken bits)).reverse)
      (2 * (inputStream bits qs).length + 1) := by
  let steps := (copyRequestsSteps qs + bits.length + 2) + (bits.reverse.length + 1)
  refine ⟨⟨steps, ?_⟩, ?_⟩
  · change copyStep^[steps] (some (initList copyMachine (inputStream bits qs))) =
      some (haltList copyMachine (qs.map (fetchToken bits)).reverse)
    rw [copyInit, iterate_add_apply, inputStream, List.append_assoc, List.singleton_append]
    change copyStep^[copyRequestsSteps qs + bits.length + 2]
      (copyStep^[bits.reverse.length + 1] (some (copyCfg (some .loadBits)
        (bits.reverse.map Glyph.bit ++ .split :: qs.bind requestCode) [] [] []))) = _
    rw [copyLoad, List.reverse_reverse, List.append_nil, copyRunRequests bits qs h, List.append_nil]
  · have hb := copyRequestsBound qs
    simp only [steps, inputStream, List.length_append, List.length_map, List.length_reverse,
      List.length_singleton]
    omega

#print axioms copyMachine
#print axioms copyMachineStackFintype
#print axioms copy_outputs

end Andreev.Bit
