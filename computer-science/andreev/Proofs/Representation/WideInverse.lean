import WideReadout

namespace Andreev.Bit

open Polynomial Andreev.Trace

universe v

variable {I : Type v} {A : Type} [Fintype A] {x : I → List A} {K T F : I → Type}
  [∀ i, Field (K i)] [∀ i, Field (F i)]
  {u : I → ℕ} {y : ∀ i, T i → K i} {U : ∀ i, Submodule (F i) (T i → Fin (u i) → F i)}
  {k : I → ℕ} {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}
  {t : ∀ i, Numbering (T i)} {r : ∀ i, WideTable (y i) (U i) (k i)}

/-- Invert the table on an arbitrary fitting polynomial supplied by its values. -/
theorem WideTableTime.inverse (time : WideTableTime x z t f r)
    (field : SizeTime x z) (prime : SizeTime x f)
    (width : SizeTime x (fun i => Numbering.fin (u i)))
    (rows : SizeTime x t) (addr : MapTime x t z y)
    (P : ∀ i, {P : (K i)[X] // P.natDegree ≤ k i ∧ ∀ a, P.eval a ∈ (r i).marked a})
    (value : MapTime x z z (fun i a => (P i).val.eval a)) :
    MatrixTime x t (fun i => Numbering.fin (u i)) f
      (fun i a j => ((r i).encode.symm (P i)).val a j) := by
  refine MatrixTime.build _ rows width prime ?_
  intro J B _ w s a j env ha hj
  have fld := field.pull s env
  have pt := (addr.pull s env).apply fld ha
  have data := (value.pull s env).apply fld pt
  refine ((time.read.pull s env).apply (width.pull s env) (prime.pull s env)
    (ha.pair data fld) hj).congr (fun _ => rfl) ?_
  intro l
  have eq := (r (s l)).reads ((r (s l)).encode.symm (P (s l))) (a l)
  rw [Equiv.apply_symm_apply] at eq
  exact congrArg (fun a => marks ((f (s l)).rank a).val) (congrFun eq (j l))

#print axioms WideTableTime.inverse

end Andreev.Bit
