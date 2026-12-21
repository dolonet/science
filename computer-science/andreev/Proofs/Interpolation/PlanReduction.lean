import FieldPlan
import MatrixReduction

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {u : FieldScope} {k : ℕ → ℕ}

theorem FieldPlan.input_scope (h : FieldPlan u k) {n m : ℕ} (c : RawCircuit n m) :
    (h.input c).atOrder u k := by
  let f := h.pick m
  refine ⟨?_,?_⟩
  · exact congrArg k f.order_eq.symm
  · have hs := h.scope m
    cases u with
    | all => trivial
    | powers p => exact hs
    | primes => exact f.degree_eq.trans hs

theorem FieldPlan.input_time (h : FieldPlan u k) {n m : List Bool → ℕ}
    (c : ∀ i, RawCircuit (n i) (m i)) (time : WordTime id (fun i => circuitWord (c i))) :
    WordTime id (fun i => (h.input (c i)).raw) := by
  have count := circuitWord_gateCount_time time
  have size := count.add (WordTime.fixed id (marks 2))
  refine (time.pair (size.pair (h.write count))).congr (fun _ => rfl) ?_
  intro i
  simp only [WideInput.raw, FieldPlan.input, WideInput.ofCircuit, FieldChoice.word,
    FieldChoice.degree_eq, FieldChoice.order_eq]

theorem FieldPlan.Solves.reduction {a : FieldPlan u k} (h : a.Solves) (nz : Bool) :
    WitnessReduction (matrixWitness u nz k) := by
  intro p R hr
  cases nz with
  | false =>
    obtain ⟨m,c,time,ok⟩ := verifier_circuits p hr.1
    obtain ⟨w, timed⟩ := h c
    have env := a.input_time c time
    obtain ⟨out,hout,exactly⟩ :=
      (timed.input env).plain env (fun i => a.input_scope (c i))
    refine ⟨out,hout,?_⟩
    intro i
    obtain ⟨e⟩ := exactly i
    exact ⟨(Equiv.subtypeEquivRight (fun b => (ok i b).symm)).trans e⟩
  | true =>
    obtain ⟨m,c,time,ok⟩ := flagged_circuits hr
    obtain ⟨w, timed⟩ := h c
    have env := a.input_time c time
    obtain ⟨out,hout,exactly⟩ := (timed.input env).nonzero env
      (fun i => a.input_scope (c i)) (fun i => (ok i).1)
    refine ⟨out,hout,?_⟩
    intro i
    obtain ⟨e⟩ := exactly i
    exact ⟨(flagEquiv (ok i).2).symm.trans e⟩

#print axioms FieldPlan.input_scope
#print axioms FieldPlan.input_time
#print axioms FieldPlan.Solves.reduction

end Andreev.Bit
