import WordArray

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {n q : I → ℕ}

/-- Write the complete fixed-width array from a procedure for one entry.
The procedure sees the original word and a unary index. -/
theorem WordTime.arrayBuild (a : ∀ t, Fin (n t) → Fin (q t))
    (rows : WordTime x (fun t => marks (n t)))
    (width : WordTime x (fun t => marks (q t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => marks (a k.1 k.2).val)) :
    WordTime x (fun t => numericTable (a t)) := by
  let J := (t : I) × Fin (n t * q t)
  let old := fun k : J => x k.1
  let idx := fun k : J => marks k.2.val
  let row : J → (t : I) × Fin (n t) :=
    fun k => ⟨k.1,(finProdFinEquiv.symm k.2).1⟩
  have data := WordTime.fst old idx
  have off := WordTime.snd old idx
  have w := data.trans (width.reindex Sigma.fst)
  have value := (data.pair (off.div w)).trans (elem.reindex row)
  exact WordTime.tabulate (fun t (k : Fin (n t*q t)) =>
      decide ((finProdFinEquiv.symm k).2.val < (a t (finProdFinEquiv.symm k).1).val))
    (rows.mul width) ((off.mod w).lt value)

#print axioms WordTime.arrayBuild

end Andreev.Bit
