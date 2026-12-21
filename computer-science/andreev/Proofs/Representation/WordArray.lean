import WordArith
import WordRange
import WordLookup
import CoefficientBits

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {n q : I → ℕ}

theorem WordTime.tabulate (f : ∀ t, Fin (n t) → B)
    (count : WordTime x (fun t => marks (n t)))
    (elem : WordTime
      (fun k : (t : I) × Fin (n t) => wordPair (x k.1) (marks k.2.val))
      (fun k => [f k.1 k.2])) :
    WordTime x (fun t => List.ofFn (f t)) := by
  refine (WordTime.rangeBind (fun t i => [f t i]) count elem).congr (fun _ => rfl) ?_
  intro t
  rw [List.ofFn_eq_map]
  induction List.finRange (n t) with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons (f t a)) ih

/-- Fixed width, in row-major order. Each block begins with as many one-bits as the value it encodes. -/
def numericTable {n q : ℕ} (a : Fin n → Fin q) : List Bool :=
  List.ofFn fun i : Fin (n*q) =>
    decide ((finProdFinEquiv.symm i).2.val < (a (finProdFinEquiv.symm i).1).val)

theorem numericTable_length {n q : ℕ} (a : Fin n → Fin q) :
    (numericTable a).length = n*q := List.length_ofFn _

private theorem mark_count (r m : ℕ) :
    (List.finRange r).bind (fun j => if j.val < m then [()] else []) = marks (min r m) := by
  induction r with
  | zero => simp [marks]
  | succ r ih =>
    rw [List.finRange_succ, List.concat_eq_append, List.append_bind, List.map_bind,
      List.bind_singleton]
    simp only [Fin.coe_castSucc,Fin.val_last,ih]
    by_cases h : r < m
    · rw [if_pos h, min_eq_left h.le, min_eq_left (show r.succ ≤ m by omega), ← show marks 1 = [()] by rfl, ← marks_add]
    · rw [if_neg h,List.append_nil, min_eq_right (by omega), min_eq_right (by omega)]

theorem WordTime.arrayEntry (a : ∀ t, Fin (n t) → Fin (q t)) (i : ∀ t, Fin (n t))
    (tab : WordTime x (fun t => numericTable (a t)))
    (width : WordTime x (fun t => marks (q t)))
    (idx : WordTime x (fun t => marks (i t).val)) :
    WordTime x (fun t => marks (a t (i t)).val) := by
  let f (t : I) (j : Fin (q t)) := if j.val < (a t (i t)).val then [()] else []
  refine (WordTime.rangeBind f width ?_).congr (fun _ => rfl) ?_
  · let old := fun k : (t : I) × Fin (q t) => x k.1
    let pos := fun k : (t : I) × Fin (q t) => marks k.2.val
    let off := fun k : (t : I) × Fin (q t) => finProdFinEquiv (i k.1,k.2)
    have data := WordTime.fst old pos
    have digit := WordTime.snd old pos
    have jump := data.trans ((width.mul idx).reindex Sigma.fst)
    have read := WordTime.ofFn
      (fun (k : (t : I) × Fin (q t)) (l : Fin (n k.1*q k.1)) =>
        decide ((finProdFinEquiv.symm l).2.val < (a k.1 (finProdFinEquiv.symm l).1).val))
      off (data.trans (tab.reindex Sigma.fst)) (digit.add jump)
    refine (read.trans (WordTime.symbol _ (fun b => if b then [()] else []))).congr
      (fun _ => rfl) ?_
    intro k
    simp [off, f]
  · intro t
    exact (mark_count _ _).trans (congrArg marks (min_eq_right (a t (i t)).isLt.le))

#print axioms WordTime.tabulate
#print axioms numericTable
#print axioms numericTable_length
#print axioms WordTime.arrayEntry

end Andreev.Bit
