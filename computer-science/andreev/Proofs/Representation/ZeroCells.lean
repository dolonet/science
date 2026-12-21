import MatrixVerifier

namespace Andreev.Bit

open DG285.Membership.FieldInput

/-- Check the zero column using an order capped by the available input length. -/
def RawMatrix.zeroCells (r : RawMatrix) : Prop :=
  ∀ i : Fin (min (r.cells.length + 1) (r.p ^ r.d)),
    r.cells.get? (min (r.cells.length + 1) (r.p ^ r.d) * i.val) = some true

theorem MatrixData.zeroCells_iff (t : MatrixData) :
    t.raw.zeroCells ↔ ∀ i, t.M (finProdFinEquiv (i, (index t.f t.hm).symm 0)) = true := by
  let q := Q t.f
  unfold RawMatrix.zeroCells
  change (∀ i : Fin (min ((List.ofFn t.M).length + 1) q),
    (List.ofFn t.M).get? (min ((List.ofFn t.M).length + 1) q * i.val) = some true) ↔ _
  have bound : q ≤ (List.ofFn t.M).length + 1 := by
    rw [List.length_ofFn]
    exact (Nat.le_mul_self q).trans (Nat.le_succ _)
  rw [min_eq_right bound]
  apply forall_congr'
  intro i
  let j := finProdFinEquiv (i, (index t.f t.hm).symm 0)
  have addr : j.val = q * i.val := by
    change ((index t.f t.hm).symm 0).val + q * i.val = q * i.val
    rw [index_zero, zero_add]
  rw [← addr, List.get?_ofFn]
  simp [List.ofFnNthVal, j.isLt]

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {r : I → RawMatrix}

theorem MatrixCost.zeroCells (h : MatrixCost x r) :
    WordTime x (fun i => [truthBit (r i).zeroCells]) := by
  let n (i : I) := min ((r i).cells.length + 1) ((r i).p ^ (r i).d)
  let env (k : (i : I) × Fin (n i)) := x k.1
  let row (k : (i : I) × Fin (n i)) := marks k.2.val
  let test (i : I) (j : Fin (n i)) := decide ((r i).cells.get? (n i * j.val) = some true)
  have count : WordTime x (fun i => marks (n i)) :=
    h.base.cappedPow h.degree (h.cells.trans (WordTime.length _))
  have read := WordTime.fst env row
  have stride := read.trans (count.reindex Sigma.fst)
  have cells := read.trans (h.cells.reindex Sigma.fst)
  have address := stride.mul (WordTime.snd env row)
  have checked := WordTime.allFin test count
    ((cells.lookup address).trans (WordTime.symbol _ (fun b => [decide (b = some true)])))
  refine checked.congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_finRange, test, truthBit_iff, RawMatrix.zeroCells, n]

#print axioms RawMatrix.zeroCells
#print axioms MatrixData.zeroCells_iff
#print axioms MatrixCost.zeroCells

end Andreev.Bit
