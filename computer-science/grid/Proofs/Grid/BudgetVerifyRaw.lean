import Grid.BudgetVerifyMeter
import Mathlib.Tactic.GCongr

/-! Binary-input verifier, with a polynomial allowance for parsing, the
bounded indexed program, and the explicitly scanned data ports. -/
namespace Grid.BudgetVerify
open Verifier Verifier.Loop

def cap (M : ℕ) := M*(2*M+M*M)

def parseCharge (M L : ℕ) : ℕ := 64*(M+L+1)^3

def verifyParsed (o : Option Box) (full : Bool) (bits : List Bool) : Bool × ℕ :=
  match o with
  | none => (false,0)
  | some x =>
    match readEvidence (volume x.h) (2^volume x.h) bits with
    | none => (false,0)
    | some e => verifyEvidence x full e

def verifyRect (full : Bool) (input evidence : List Bool) : Bool × ℕ :=
  let v := verifyParsed (readRect input) full evidence
  (v.1,parseCharge input.length evidence.length + v.2)

def verifyRow (full : Bool) (input evidence : List Bool) : Bool × ℕ :=
  let v := verifyParsed (readRow input) full evidence
  (v.1,parseCharge input.length evidence.length + v.2)

noncomputable def Box.yes (x : Box) (full : Bool) : Prop :=
  Certificate.Dictionary (screen x.h) full x.target (Pipeline.little x.budget)

theorem verifyParsed_value (x : Box) (full : Bool) (bits : List Bool) :
    (verifyParsed (some x) full bits).1 = checker x full bits := by
  simp only [checker,verifyParsed]
  cases readEvidence (volume x.h) (2^volume x.h) bits with
  | none => rfl
  | some e => exact verifyEvidence_value x full e

private theorem readEvidence_bits {n N : ℕ} {bits : List Bool} {e : Evidence n N}
    (h : readEvidence n N bits = some e) : e.bits = bits := by
  simp only [readEvidence] at h
  split at h
  · injection h with h
    rw [← h]
  · contradiction

private theorem parsed_sound (o : Option Box) (full : Bool) (bits : List Bool)
    (h : (verifyParsed o full bits).1 = true) : ∃ x, o = some x ∧ x.yes full := by
  cases o with
  | none => contradiction
  | some x =>
    have hv := h
    rw [verifyParsed_value] at hv
    have hl : bits.length ≤ x.rows.length * stride (volume x.h) := by
      unfold checker at hv
      cases he : readEvidence (volume x.h) (2^volume x.h) bits with
      | none => simp [he] at hv
      | some e =>
        have hb := e.length_eq
        rw [readEvidence_bits he] at hb
        rw [hb,x.full_rows]
        exact Nat.mul_le_mul_right _ e.bounded
    exact ⟨x,rfl,(checker_correct x full).mpr ⟨bits,hl,hv⟩⟩

private theorem parsed_complete (o : Option Box) (full : Bool) (M : ℕ)
    (hM : ∀ x, o = some x → x.rows.length ≤ M) :
    (∃ x, o = some x ∧ x.yes full) ↔
      ∃ bits, bits.length ≤ cap M ∧ (verifyParsed o full bits).1 = true := by
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨bits,hl,hv⟩ := (checker_correct x full).mp hy
    refine ⟨bits,hl.trans (evidence_input_bound x M (hM x hx)),?_⟩
    rw [hx,verifyParsed_value,hv]
  · rintro ⟨bits,_,hb⟩
    exact parsed_sound o full bits hb

theorem verifyRect_exact (full : Bool) (bits : List Bool) :
    (∃ x, readRect bits = some x ∧ x.yes full) ↔
      ∃ evidence, evidence.length ≤ cap bits.length ∧ (verifyRect full bits evidence).1 = true :=
  parsed_complete (readRect bits) full _ (fun _ hx => (readRect_dimensions hx).2.2)

theorem verifyRow_exact (full : Bool) (bits : List Bool) :
    (∃ x, readRow bits = some x ∧ x.yes full) ↔
      ∃ evidence, evidence.length ≤ cap bits.length ∧ (verifyRow full bits evidence).1 = true :=
  parsed_complete (readRow bits) full _ (fun _ hx => (readRow_dimensions hx).2.2)

theorem verifyRect_reject (full : Bool) (bits evidence : List Bool) (h : readRect bits = none) :
    (verifyRect full bits evidence).1 = false := by simp [verifyRect,verifyParsed,h]

theorem verifyRow_reject (full : Bool) (bits evidence : List Bool) (h : readRow bits = none) :
    (verifyRow full bits evidence).1 = false := by simp [verifyRow,verifyParsed,h]

def totalCharge (M L : ℕ) :=
  parseCharge M L + (16*(3*M+L+1)+4)*work M M M M M + 1

private theorem work_enlarge {d n N k M : ℕ}
    (hd : d ≤ M) (hn : n ≤ M) (hN : N ≤ M) (hk : k ≤ M) :
    work d n N N k ≤ work M M M M M := by
  dsimp only [work,ruleWork,hitWork,doubleFold,Gate.foldSize]
  gcongr

private theorem parsed_bound (o : Option Box) (full : Bool) (M : ℕ) (bits : List Bool)
    (hM : ∀ x, o = some x →
      x.sides.length ≤ M ∧ x.budget.length ≤ M ∧ x.rows.length ≤ M) :
    (verifyParsed o full bits).2 ≤ (16*(3*M+bits.length+1)+4)*work M M M M M+1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some x =>
    obtain ⟨hd,hk,hN⟩ := hM x rfl
    have hn := (cell_input_bound x).trans hN
    rw [x.full_rows] at hN
    simp only [verifyParsed]
    cases he : readEvidence (volume x.h) (2^volume x.h) bits with
    | none => exact Nat.zero_le _
    | some e =>
      have hbits := readEvidence_bits he
      have hp : portCharge x e.bits.length+4 ≤ 16*(3*M+bits.length+1)+4 := by
        unfold portCharge
        rw [hbits]
        have hLen := hN
        rw [← x.full_rows] at hLen
        omega
      exact (verifyEvidence_cost x full e).trans
        (Nat.add_le_add_right (Nat.mul_le_mul hp (work_enlarge hd hn hN hk)) 1)

theorem verifyRect_time (full : Bool) (bits evidence : List Bool) :
    (verifyRect full bits evidence).2 ≤ totalCharge bits.length evidence.length := by
  have h := parsed_bound (readRect bits) full bits.length evidence
    (fun _ hx => readRect_dimensions hx)
  simp only [verifyRect,totalCharge]
  omega

theorem verifyRow_time (full : Bool) (bits evidence : List Bool) :
    (verifyRow full bits evidence).2 ≤ totalCharge bits.length evidence.length := by
  have h := parsed_bound (readRow bits) full bits.length evidence
    (fun _ hx => readRow_dimensions hx)
  simp only [verifyRow,totalCharge]
  omega

end Grid.BudgetVerify
