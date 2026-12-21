import OffsetSpec

namespace Andreev.Bit

open Andreev.Projection (BoundedPolynomial)

/-- Construct the shifted table in row-major order from explicit field tables. -/
theorem WordTime.offsetMatrix_time {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {q k : I → ℕ} {K : I → Type} [∀ t, Field (K t)]
    (e : ∀ t, Fin (q t) ≃ K t) (f : ∀ t, BoundedPolynomial (K t) (k t))
    {M : ∀ t, Fin (q t * q t) → Bool}
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (coeffs : WordTime x (fun t => bitTape (e t) (f t)))
    (matrix : WordTime x (fun t => List.ofFn (M t))) :
    WordTime x (fun t => List.ofFn (offsetMatrix (e t) (M t) (f t))) := by
  refine WordTime.tabulate (fun t => offsetMatrix (e t) (M t) (f t)) (width.mul width) ?_
  let J := (t : I) × Fin (q t * q t)
  let env (j : J) := x j.1
  let index (j : J) := marks j.2.val
  let input (j : J) := wordPair (env j) (index j)
  let row (j : J) : Fin (q j.1) := (finProdFinEquiv.symm j.2).1
  let col (j : J) : Fin (q j.1) := (finProdFinEquiv.symm j.2).2
  have readEnv := WordTime.fst env index
  have readIndex := WordTime.snd env index
  have readWidth := readEnv.trans (width.reindex Sigma.fst)
  have readRow : WordTime input (fun j => marks (row j).val) :=
    readIndex.div readWidth
  have readCol : WordTime input (fun j => marks (col j).val) :=
    readIndex.mod readWidth
  let evalIndex (j : J) := (e j.1).symm ((f j.1).val.eval (e j.1 (row j)))
  have readEval : WordTime input (fun j => marks (evalIndex j).val) :=
    WordTime.hornerEval (fun j : J => e j.1) (fun j => f j.1)
      (fun j => e j.1 (row j)) readWidth
      (readEnv.trans (degree.reindex Sigma.fst))
      (readEnv.trans (zero.reindex Sigma.fst))
      (readEnv.trans (addTable.reindex Sigma.fst))
      (readEnv.trans (mulTable.reindex Sigma.fst))
      (readEnv.trans (coeffs.reindex Sigma.fst))
      (readRow.congr (fun _ => rfl) (fun j => by rw [Equiv.symm_apply_apply]))
  let shiftedCol (j : J) := (e j.1).symm (e j.1 (col j) + (f j.1).val.eval (e j.1 (row j)))
  have readShifted : WordTime input (fun j => marks (shiftedCol j).val) := by
    simpa only [shiftedCol, evalIndex, Equiv.apply_symm_apply] using
      (WordTime.opEntry (fun j : J => e j.1) (fun _ => (· + ·)) col evalIndex
        readWidth (readEnv.trans (addTable.reindex Sigma.fst)) readCol readEval)
  let address (j : J) := finProdFinEquiv (row j, shiftedCol j)
  exact WordTime.ofFn (fun j : J => M j.1) address
    (readEnv.trans (matrix.reindex Sigma.fst)) (readShifted.add (readWidth.mul readRow))

#print axioms WordTime.offsetMatrix_time

end Andreev.Bit
