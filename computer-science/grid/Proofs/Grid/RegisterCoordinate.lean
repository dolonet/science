import Grid.RegisterBinding

/-! Signed coordinates are compared using two nonnegative subtotals,
one axis at a time. The lists of signs belong to the script. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

open ScanDigits (SignedRow)

def subtotal (x : Document l) (j : Fin x.d) (neg : Bool) : Direct.Arg x.m → ℕ
  | [] => 0
  | r::t => (if r.negative = neg then x.coordinate r.row j else 0) + subtotal x j neg t

theorem subtotal_code (F : Fields l) (h : Bound C x u) (j : ∀ i, Fin (x i).d)
    (hj : Have C (fun i => (j i).val)) (neg : Bool) (z : Direct.Arg a) :
    Have C (fun i => subtotal (x i) (j i) neg ((u i).arg z)) := by
  induction z with
  | nil => exact Have.const 0
  | cons r t ih =>
    have hv := F.coord h.linked (fun i => (u i).x r.row) (h.cells r.row) j hj
    have hc : Test C (fun _ => decide (r.negative = neg)) := Test.const _
    exact ((hc.branch hv (Have.const 0)).add ih).congr (by
      intro i; simp [Sub.arg,Sub.row,subtotal])

theorem subtotal_sum (x : Document l) (j : Fin x.d) (z : Direct.Arg x.m)
    (a : ScanDigits.AxisRun) :
    (z.foldl (ScanDigits.foldStep x.m (BookTape.readLayout x.bits).2.unread j) a).total =
      a.total + subtotal x j false z - subtotal x j true z := by
  induction z generalizing a with
  | nil => simp [subtotal]
  | cons r t ih =>
    rw [List.foldl_cons,ih]
    rcases r with ⟨r,_|_⟩ <;>
      simp [ScanDigits.foldStep,SignedRow.value,subtotal,Document.coordinate] <;> ring

def axis (x : Document l) (z : Direct.Arg x.m) (j : Fin x.d) :=
  decide (subtotal x j false z = subtotal x j true z)

theorem axes_eq (x : Document l) (z : Direct.Arg x.m) (k : ℕ) (hk : k ≤ x.d)
    (a : ScanDigits.Comparison) :
    (ScanDigits.scanAxes x.m (BookTape.readLayout x.bits).2.unread z k hk a).equal = true ↔
      a.equal = true ∧ ∀ j : Fin x.d, j.val < k → axis x z j = true := by
  induction k generalizing a with
  | zero => simp [ScanDigits.scanAxes]
  | succ k ih =>
    simp only [ScanDigits.scanAxes,ih,Bool.and_eq_true,ScanDigits.sumRun,subtotal_sum,
      zero_add,decide_eq_true_eq,sub_eq_zero,Nat.cast_inj,axis]
    constructor
    · rintro ⟨⟨ha,he⟩,ht⟩
      refine ⟨ha,fun j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hq
      · exact ht j hlt
      · exact (Fin.ext hq : j = ⟨k,hk⟩).symm ▸ he
    · rintro ⟨ha,he⟩
      exact ⟨⟨ha,he ⟨k,hk⟩ (Nat.lt_succ_self k)⟩,fun i h => he i (by omega)⟩

end Grid.Register
