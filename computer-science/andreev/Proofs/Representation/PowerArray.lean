import SolveTime
import CoefficientBits

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R K E : I → Type} [∀ i, Field (K i)] [∀ i, Field (E i)]
  {e : ∀ i, Numbering (R i)} {k : ∀ i, Numbering (K i)} {l : ∀ i, Numbering (E i)}
  {n : I → ℕ} {u : ∀ i, R i → K i}

/-- Build the array of successive powers of each row value. -/
theorem FieldTime.powerArray (h : FieldTime x k) (rows : SizeTime x e)
    (cols : WordTime x (fun i => marks (n i))) (a : MapTime x e k u) :
    MatrixTime x e (fun i => Numbering.fin (n i)) k
      (fun i r (j : Fin (n i)) => u i r ^ j.val) := by
  refine MatrixTime.build _ rows (show SizeTime x (fun i => Numbering.fin (n i)) from cols) h.size ?_
  intro J B _ y s r j env hr hj
  have field := h.pull s env
  exact field.pow ((a.pull s env).apply field.size hr) hj

/-- Evaluate a coefficient array after mapping its coefficients into the target field. -/
theorem FieldTime.evalMappedFin (h : FieldTime x l)
    (cols : WordTime x (fun i => marks (n i))) (φ : ∀ i, K i →+* E i)
    (hφ : MapTime x k l (fun i a => φ i a))
    {coefficients : ∀ i, Fin (n i) → K i}
    (hc : MapTime x (fun i => Numbering.fin (n i)) k coefficients)
    {z : ∀ i, E i} (hz : ValueTime x l z) :
    ValueTime x l (fun i => ∑ j : Fin (n i), φ i (coefficients i j) * z i ^ j.val) := by
  -- The embedding table has one block of positive target width per source element.
  have source : SizeTime x k := by
    let table (i : I) := numericTable (fun j => (l i).rank (φ i ((k i).elem j)))
    have len := (show WordTime x table from hφ).trans (WordTime.length table)
    refine (len.div h.size).congr (fun _ => rfl) ?_
    intro i
    change marks ((table i).length / (l i).size) = marks (k i).size
    rw [show (table i).length = (k i).size * (l i).size from numericTable_length _]
    have positive : 0 < (l i).size :=
      Nat.zero_lt_of_lt ((l i).rank 0).isLt
    exact congrArg marks (Nat.mul_div_cancel _ positive)
  refine h.sumFin cols (fun i j => φ i (coefficients i j) * z i ^ j.val) ?_
  intro J B _ y s j env idx
  have field := h.pull s env
  have coeff := (hc.pull s env).apply (source.pull s env)
    (show ValueTime y (fun t => Numbering.fin (n (s t))) j from idx)
  exact field.mul ((hφ.pull s env).apply field.size coeff) (field.pow (hz.pull s env) idx)

#print axioms FieldTime.powerArray
#print axioms FieldTime.evalMappedFin

end Andreev.Bit
