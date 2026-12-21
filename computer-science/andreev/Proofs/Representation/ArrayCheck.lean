import PresentedReadout

namespace Andreev.Bit

private def arrayCell {n q : ℕ} (w : List Bool) (i : Fin n) (a j : Fin q) : Bool :=
  decide (w.get? (j.val + q * i.val) = some (decide (j.val < a.val)))

private def arrayRow {n q : ℕ} (w : List Bool) (i : Fin n) (a : Fin q) : Bool :=
  (List.finRange q).all (arrayCell w i a)

private def arrayRows (n q : ℕ) (w : List Bool) : Bool :=
  (List.finRange n).all (fun i => (List.finRange q).any (arrayRow w i))

/-- Check the length and verify that each row encodes a value of the given width. -/
noncomputable def validArray (n q : ℕ) (w : List Bool) : Bool :=
  decide (w.length = n * q) && arrayRows n q w

private theorem numericTable_cell {n q : ℕ} (a : Fin n → Fin q) (i : Fin n)
    (j : Fin q) :
    (numericTable a).get? (j.val + q * i.val) = some (decide (j.val < (a i).val)) := by
  let k := finProdFinEquiv (i, j)
  change (numericTable a).get? k.val = _
  rw [numericTable, List.get?_ofFn]
  simp only [List.ofFnNthVal, dif_pos k.isLt]
  change some (decide ((finProdFinEquiv.symm k).2.val <
    (a (finProdFinEquiv.symm k).1).val)) = _
  simp [k]

theorem validArray_iff {n q : ℕ} {w : List Bool} :
    validArray n q w = true ↔ ∃ a : Fin n → Fin q, numericTable a = w := by
  simp only [validArray, Bool.and_eq_true, decide_eq_true_eq, arrayRows, arrayRow,
    arrayCell, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, true_and]
  constructor
  · intro ⟨len, rows⟩
    choose a ha using rows
    refine ⟨a, List.ext_get?' ?_⟩
    intro k hk
    rw [numericTable_length, len, max_self] at hk
    let idx : Fin (n * q) := ⟨k, hk⟩
    let ij := finProdFinEquiv.symm idx
    have e : ij.2.val + q * ij.1.val = k :=
      congrArg Fin.val (finProdFinEquiv.apply_symm_apply idx)
    rw [← e, numericTable_cell, ha]
  · rintro ⟨a, rfl⟩
    exact ⟨numericTable_length a, fun i => ⟨a i, numericTable_cell a i⟩⟩

private theorem wordTime_arrayRow {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {n q : I → ℕ} {w : I → List Bool}
    (i : ∀ t, Fin (n t)) (a : ∀ t, Fin (q t))
    (width : WordTime x (fun t => marks (q t))) (bits : WordTime x w)
    (row : WordTime x (fun t => marks (i t).val))
    (candidate : WordTime x (fun t => marks (a t).val)) :
    WordTime x (fun t => [arrayRow (w t) (i t) (a t)]) := by
  apply WordTime.allFin (fun t j => arrayCell (w t) (i t) (a t) j) width
  let J := (t : I) × Fin (q t)
  let env (k : J) := x k.1
  let pos (k : J) := marks k.2.val
  have old := WordTime.fst env pos
  have digit := WordTime.snd env pos
  have offset := digit.add (old.trans ((width.mul row).reindex Sigma.fst))
  have read := (old.trans (bits.reindex Sigma.fst)).lookup offset
  have expect := digit.lt (old.trans (candidate.reindex Sigma.fst))
  let matchBit (b : Bool) :=
    read.trans (WordTime.symbol _ (fun cell => [decide (cell = some b)]))
  refine (expect.cond (matchBit true) (matchBit false)).congr (fun _ => rfl) ?_
  intro k
  change (if decide (k.2.val < (a k.1).val) = true then _ else _) = _
  by_cases h : k.2.val < (a k.1).val <;> simp [arrayCell, h]

theorem WordTime.validArray {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {n q : I → ℕ} {w : I → List Bool}
    (rows : WordTime x (fun t => marks (n t)))
    (width : WordTime x (fun t => marks (q t))) (bits : WordTime x w) :
    WordTime x (fun t => [Andreev.Bit.validArray (n t) (q t) (w t)]) := by
  have len := (bits.trans (WordTime.length w)).equal (rows.mul width)
  have check : WordTime x (fun t => [arrayRows (n t) (q t) (w t)]) := by
    apply WordTime.allFin (fun t i => (List.finRange (q t)).any (arrayRow (w t) i)) rows
    let J := (t : I) × Fin (n t)
    let env (k : J) := x k.1
    let pos (k : J) := marks k.2.val
    let input (k : J) := wordPair (env k) (pos k)
    have old := WordTime.fst env pos
    have row := WordTime.snd env pos
    have widthJ := old.trans (width.reindex Sigma.fst)
    have bitsJ := old.trans (bits.reindex Sigma.fst)
    apply WordTime.anyFin (fun k a => arrayRow (w k.1) k.2 a) widthJ
    let K := (k : J) × Fin (q k.1)
    let index (v : K) := marks v.2.val
    have base := WordTime.fst (fun v : K => input v.1) index
    exact wordTime_arrayRow (fun v : K => v.1.2) (fun v : K => v.2)
      (base.trans (widthJ.reindex Sigma.fst)) (base.trans (bitsJ.reindex Sigma.fst))
      (base.trans (row.reindex Sigma.fst)) (WordTime.snd (fun v : K => input v.1) index)
  refine (len.cond check (WordTime.fixed x [false])).congr (fun _ => rfl) ?_
  intro t
  by_cases h : (w t).length = n t * q t <;> simp [Andreev.Bit.validArray, h]

#print axioms validArray
#print axioms validArray_iff
#print axioms WordTime.validArray

end Andreev.Bit
