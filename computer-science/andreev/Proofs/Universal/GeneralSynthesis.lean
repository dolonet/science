import AllMonomials
import GeneratorImages
import NetTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls Polynomial
open scoped BigOperators

theorem general_coeff {K F : Type} [Field F] [Field K] [Fintype K] [Algebra F K]
    {n : ℕ} (w : Fin n × K → F) (j : Fin n) :
    (synthesize F (allMono K n) w).val.coeff j.val =
      ∑ c : Fin n × K, if c.1 = j then algebraMap F K (w c) * c.2 else 0 := by
  change ((∑ c, w c • allMono K n c : Poly K n) : K[X]).coeff j.val = _
  rw [Submodule.coe_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (w c • monomial c.1.val c.2).coeff j.val = _
  simp [coeff_smul, coeff_monomial, Algebra.smul_def, Fin.ext_iff]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K F : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, Algebra (F i) (K i)] {n : I → ℕ}
  {k : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}

/-- Read a coefficient by summing the embedded weights times the matching monomial coefficients. -/
theorem FieldTime.generalSynthesis (h : FieldTime x k) (ns : WordTime x (fun i => marks (n i)))
    (fs : SizeTime x f) (emb : MapTime x f k (fun i => algebraMap (F i) (K i)))
    {w : ∀ i, Fin (n i) × K i → F i}
    (hw : MapTime x (fun i => (Numbering.fin (n i)).prod (k i)) f w) :
    MapTime x (fun i => Numbering.fin (n i)) k
      (fun i j => (synthesize (F i) (allMono (K i) (n i)) (w i)).val.coeff j.val) := by
  have degrees := SizeTime.fin ns
  have monomials := degrees.prod h.size
  refine MapTime.build _ degrees h.size ?_
  intro J B _ y s j env hj
  simp only [general_coeff]
  refine (h.pull s env).sum (monomials.pull s env) _ ?_
  intro L C _ z r c input hc
  have ops := (h.pull s env).pull r input
  have weight := ((hw.pull s env).pull r input).apply ((fs.pull s env).pull r input) hc
  have embedded := ((emb.pull s env).pull r input).apply ops.size weight
  refine (ValueTime.cond ((hc.fst ops.size).eq (hj.pull r input))
    (ops.mul embedded (hc.snd ops.size)) ops.zero).congr (fun _ => rfl) ?_
  intro t
  simp only [truthBit_iff]

end Andreev.Bit

#print axioms Andreev.Bit.general_coeff
#print axioms Andreev.Bit.FieldTime.generalSynthesis
