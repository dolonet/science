import Grid.StackNested

/-! Place both instances of the stack machine under one bound.
The header of each stack is external. Both clocks are represented by
bounded digits, so their widths do not grow with the number of ticks. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

def invoke (P : Port F) (b : Engine) : Action (Op X l)
  | .check r f => nested P r f b
  | .bit x => ReaderStep.bit x
  | .equal a c => ReaderStep.bit
      (((BookTape.compareBookInput (d:=d) P.bits a c).map ScanDigits.Comparison.equal).getD false)

theorem invoke_eq (P : Port F) (b : Engine) :
    invoke P b = operation P b := by
  funext a
  cases a <;> simp only [invoke,operation,nested_eq]

def outer (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :=
  drive (invoke P b) (start P b p) t (.enter [],s)

theorem outer_run (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    outer P b p s (clock P.bits.length p) =
      (.ret [] (decideBits P b p s).1,(decideBits P b p s).2) := by
  rw [outer,invoke_eq]
  exact (dispatch P b p s).1

def bitsPerWord (M : ℕ) := (4*M+7).size

theorem simultaneous (P : Port F) (b : Engine) (p : Program) (s : List Bool)
    (q : Plan X B i) (hi : i ≤ 38) (t u : ℕ) :
    (pack (outer P b p s t).1).length +
      (pack (inner P q u).1).length ≤ (rank p+40)*bitsPerWord P.bits.length := by
  rw [outer,invoke_eq,show rank p+40=rank p+1+(38+1) by omega,add_mul]
  exact Nat.add_le_add ((dispatch P b p s).2 t)
    (((inner_run P q).2 u).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)))

theorem grades : clauseGrade 19+1 ≤ 38 ∧ clauseGrade 20 ≤ 38 ∧ clauseGrade 17 ≤ 38 := by
  decide

theorem timeDigits (M h a : ℕ) (ha : a ≤ steps M h) :
    a.size ≤ (h+1)*bitsPerWord M := by
  apply Nat.size_le.mpr
  rw [mul_comm (h+1),pow_mul,pow_succ,mul_comm]
  have hw : M+4 < 2 ^ bitsPerWord M :=
    (show M+4 ≤ 4*M+7 by omega).trans_lt (Nat.lt_size_self _)
  exact ha.trans_lt (Nat.mul_lt_mul_of_lt_of_le (by omega)
    (Nat.pow_le_pow_left hw.le h) (by exact Nat.pow_pos (by omega)))

theorem withTimers (P : Port F) (b : Engine) (p : Program) (s : List Bool)
    (q : Plan X B i) (hi : i ≤ 38) (t u : ℕ)
    (ht : t ≤ clock P.bits.length p) (hu : u ≤ steps P.bits.length i) :
    (pack (outer P b p s t).1).length +
      (pack (inner P q u).1).length + (t.size + u.size) ≤
        (2*(rank p+40))*bitsPerWord P.bits.length := by
  rw [two_mul,add_mul]
  refine Nat.add_le_add (simultaneous P b p s q hi t u) ?_
  have h := Nat.add_le_add (timeDigits _ (rank p) t ht) (timeDigits _ i u hu)
  rw [← add_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

end Grid.Physical.Dispatch
