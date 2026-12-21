import CompileTime
import LayerUniform
import LayerInvariant

namespace Andreev.Unroll

open Andreev.Bit Andreev.Network Polynomial

/-- Hardwire the first word of the verifier. Exactly the prescribed
number of input nodes remain, one for each witness bit. -/
theorem verifier_circuits (p : Polynomial ℕ) {R : BitRelation} (h : VerifierTime R) :
    ∃ (s : List Bool → ℕ) (c : ∀ x : List Bool, RawCircuit (p.eval x.length) (s x)),
      WordTime id (fun x => circuitWord (c x)) ∧
      ∀ x w, (c x).accepted w ↔ R x (List.ofFn w) := by
  obtain ⟨C,fin,d,rule,q,run⟩ := verifier_layers h
  letI := fin
  let enc := Fintype.equivFin C
  let n (x : List Bool) := p.eval x.length
  let N (x : List Bool) := x.length + n x
  let T (x : List Bool) := q.eval (N x)
  let L (x : List Bool) := N x + d * T x
  have len := WordTime.length (id : List Bool → List Bool)
  have size := len.poly p
  have steps := (len.add size).poly q
  have width := (len.add size).add ((WordTime.fixed id (marks d)).mul steps)
  have gen := layerProgram_time rule enc (WordTime.self (id : List Bool → List Bool))
    width size steps
  obtain ⟨s,c,time,eval⟩ := program_circuits gen (fun _ => Nat.succ_pos _)
  refine ⟨s,c,time,?_⟩
  intro x w
  obtain ⟨z,ok,hout⟩ := eval x w
  have final : (c x).eval w (c x).output =
      rule.read (rule.row (wordPair x (List.ofFn w)) (L x) (T x) 0) :=
    hout.trans (agrees_read ok)
  have ans := run x (List.ofFn w)
  rw [LayerRule.answer,wordPair_length,List.length_ofFn] at ans
  exact (iff_of_eq (congrArg (fun a => a = true) (final.trans ans))).trans (truthBit_iff _)

#print axioms verifier_circuits

end Andreev.Unroll
