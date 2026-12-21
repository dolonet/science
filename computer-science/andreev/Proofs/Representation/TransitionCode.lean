import WordArray
import OneCopyRead

namespace Andreev.Bit

/-- The result of a binary operation at each row-major pair of argument indices. -/
def opValues {K : Type} {q : ℕ} (e : Fin q ≃ K) (op : K → K → K) :
    Fin (q * q) → Fin q :=
  fun i =>
    let args := finProdFinEquiv.symm i
    e.symm (op (e args.1) (e args.2))

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {q : I → ℕ} {K : I → Type}

/-- Read an operation result using its explicit numeric table and two unary argument indices. -/
theorem WordTime.opEntry (e : ∀ t, Fin (q t) ≃ K t) (op : ∀ t, K t → K t → K t)
    (a b : ∀ t, Fin (q t))
    (width : WordTime x (fun t => marks (q t)))
    (table : WordTime x (fun t => numericTable (opValues (e t) (op t))))
    (leftArg : WordTime x (fun t => marks (a t).val))
    (rightArg : WordTime x (fun t => marks (b t).val)) :
    WordTime x (fun t => marks ((e t).symm (op t (e t (a t)) (e t (b t)))).val) := by
  let addr (t : I) := finProdFinEquiv (a t, b t)
  have address : WordTime x (fun t => marks (addr t).val) :=
    rightArg.add (width.mul leftArg)
  refine (WordTime.arrayEntry (fun t => opValues (e t) (op t)) addr table width
    address).congr (fun _ => rfl) ?_
  intro t
  simp [addr, opValues]

/-- Compile a Horner transition table using the explicit field operation tables. -/
theorem WordTime.transitionCode [∀ t, Field (K t)]
    (e : ∀ t, Fin (q t) ≃ K t) (u : ∀ t, K t)
    (width : WordTime x (fun t => marks (q t)))
    (addTable : WordTime x (fun t => numericTable (opValues (e t) (· + ·))))
    (mulTable : WordTime x (fun t => numericTable (opValues (e t) (· * ·))))
    (point : WordTime x (fun t => marks ((e t).symm (u t)).val)) :
    WordTime x (fun t => encodeOp (.table (transitions (e t) (u t)))) := by
  let value (t : I) (i : Fin (q t * q t)) :=
    let args := finProdFinEquiv.symm i
    (e t).symm (e t args.1 + u t * e t args.2)
  have entries : WordTime x
      (fun t => (List.finRange (q t * q t)).bind (fun i => entry (value t i).val)) := by
    refine WordTime.rangeBind (fun t i => entry (value t i).val) (width.mul width) ?_
    let J := (t : I) × Fin (q t * q t)
    let env (j : J) := x j.1
    let index (j : J) := marks j.2.val
    let input (j : J) := wordPair (env j) (index j)
    let args (j : J) := finProdFinEquiv.symm j.2
    have readEnv := WordTime.fst env index
    have readIndex := WordTime.snd env index
    have readWidth := readEnv.trans (width.reindex Sigma.fst)
    have readLeft : WordTime input (fun j => marks (args j).1.val) :=
      readIndex.div readWidth
    have readRight : WordTime input (fun j => marks (args j).2.val) :=
      readIndex.mod readWidth
    let product (j : J) := (e j.1).symm (u j.1 * e j.1 (args j).2)
    have readProduct : WordTime input (fun j => marks (product j).val) := by
      simpa only [product, Equiv.apply_symm_apply] using
        (WordTime.opEntry (fun j : J => e j.1) (fun _ => (· * ·))
          (fun j => (e j.1).symm (u j.1)) (fun j => (args j).2)
          readWidth (readEnv.trans (mulTable.reindex Sigma.fst))
          (readEnv.trans (point.reindex Sigma.fst)) readRight)
    have readValue : WordTime input (fun j => marks (value j.1 j.2).val) := by
      simpa only [value, args, product, Equiv.apply_symm_apply] using
        (WordTime.opEntry (fun j : J => e j.1) (fun _ => (· + ·))
          (fun j => (args j).1) product readWidth
          (readEnv.trans (addTable.reindex Sigma.fst)) readLeft readProduct)
    have ticks := readValue.trans (WordTime.map _ (fun _ => Token.tick))
    refine (ticks.append (WordTime.fixed input [Token.sep])).congr (fun _ => rfl) ?_
    intro j
    simp [entry, marks]
  have framed := (WordTime.fixed x [Token.start]).append
    (entries.append (WordTime.fixed x [Token.stop]))
  refine framed.congr (fun _ => rfl) ?_
  intro t
  simp [encodeOp, transitions, value, List.ofFn_eq_map, List.map_bind]

#print axioms opValues
#print axioms WordTime.opEntry
#print axioms WordTime.transitionCode

end Andreev.Bit
