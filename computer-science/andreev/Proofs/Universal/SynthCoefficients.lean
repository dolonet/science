import AllMonomials
import GeneratorImages
import ExternalTime
import PairSolve
import NetTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls Polynomial
open scoped BigOperators

private theorem synthesize_coeff {K : Type} [Field K] [Fintype K] [Algebra Bit K]
    {n : ℕ} (w : Fin n × K → Bit) (j : Fin n) :
    (synthesize Bit (allMono K n) w).val.coeff j.val =
      ∑ c : Fin n × K, if c.1 = j then (if w c = 0 then 0 else c.2) else 0 := by
  change ((∑ c, w c • allMono K n c : Poly K n) : K[X]).coeff j.val = _
  rw [Submodule.coe_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases binary (w c) with hz | ho
  · simp [hz]
  · simp [ho, allMono, coeff_monomial, Fin.ext_iff]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (K i)] [∀ i, DecidableEq (K i)]
  {n : I → ℕ} {k : ∀ i, Numbering (K i)}

/-- Read each synthesized coefficient by summing the selected monomials at its degree. -/
theorem FieldTime.synthCoefficients (h : FieldTime x k) (ns : WordTime x (fun i => marks (n i)))
    (num : Numbering Bit) {w : ∀ i, Fin (n i) × K i → Bit}
    (hw : MapTime x (fun i => (Numbering.fin (n i)).prod (k i)) (fun _ => num) w) :
    MapTime x (fun i => Numbering.fin (n i)) k
      (fun i j => (synthesize Bit (allMono (K i) (n i)) (w i)).val.coeff j.val) := by
  have degrees := SizeTime.fin ns
  have monomials := degrees.prod h.size
  have bits : SizeTime x (fun _ => num) := WordTime.fixed x _
  refine MapTime.build _ degrees h.size ?_
  intro J B _ y s j env hj
  simp only [synthesize_coeff]
  refine (h.pull s env).sum (monomials.pull s env) _ ?_
  intro L C _ z r c input hc
  have ops := (h.pull s env).pull r input
  have bit := ((hw.pull s env).pull r input).apply ((bits.pull s env).pull r input) hc
  have zero : ValueTime z (fun _ => num) (fun _ => 0) := WordTime.fixed z _
  exact ValueTime.iteProp ((hc.fst ops.size).eq (hj.pull r input))
    (ValueTime.iteProp (bit.eq zero) ops.zero (hc.snd ops.size)) ops.zero

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.synthCoefficients
