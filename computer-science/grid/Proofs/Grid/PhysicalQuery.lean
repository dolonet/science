import Grid.PhysicalBits

/-! Address expressions for queries. Arithmetic on a complete point
is only used to state the meaning of the query. Actual equality scans
signed addresses one axis at a time. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}

abbrev Addr (X : Finset (Point (Fin d))) := List (SignedRow X.card)

def coords (D : Tape X l) (i : Fin X.card) := (D.cell i).val
def denote (D : Tape X l) (a : Addr X) := signedSum (coords D) a

def named (D : Tape X l) (x : ↥X) : Addr X := [⟨(locate D x).val,false⟩]
def inverse (a : Addr X) : Addr X := a.map SignedRow.flip
def diff (a b : Addr X) := a ++ inverse b

@[simp] theorem denote_nil (D : Tape X l) : denote D [] = 0 := by
  funext _
  simp [denote,signedSum,ScanDigits.atAxis]

@[simp] theorem denote_named (D : Tape X l) (x : ↥X) : denote D (named D x) = x.val := by
  funext i
  simp [denote,named,signedSum,ScanDigits.atAxis,coords,(locate D x).property,SignedRow.value]

@[simp] theorem denote_append (D : Tape X l) (a b : Addr X) :
    denote D (a++b) = denote D a + denote D b :=
  funext (ScanDigits.atAxis_concat _ _ _)

@[simp] theorem denote_inverse (D : Tape X l) (a : Addr X) :
    denote D (inverse a) = -denote D a :=
  funext (ScanDigits.atAxis_flip _ _)

@[simp] theorem denote_diff (D : Tape X l) (a b : Addr X) :
    denote D (diff a b) = denote D a - denote D b := by simp [diff,sub_eq_add_neg]

def shiftBy (D : Tape X l) (z : Offset X) : Addr X := diff (named D z.1) (named D z.2)
def zval (D : Tape X l) (r : Reg X l) : Addr X :=
  (r.z.map (shiftBy D)).getD []
def xval (D : Tape X l) (r : Reg X l) : Addr X :=
  (r.x.map (named D)).getD []

@[simp] theorem shift_meaning (D : Tape X l) (z : Offset X) :
    denote D (shiftBy D z) = vector z := by simp [shiftBy,vector]

@[simp] theorem z_meaning (D : Tape X l) (r : Reg X l) :
    denote D (zval D r) = r.zval := by
  cases h : r.z <;> simp [zval,Reg.zval,h]

@[simp] theorem x_meaning (D : Tape X l) (r : Reg X l) :
    denote D (xval D r) = r.xval := by
  cases h : r.x <;> simp [xval,Reg.xval,h]

theorem z_length (D : Tape X l) (r : Reg X l) : (zval D r).length ≤ 2 := by
  cases h : r.z <;> simp [zval,h,shiftBy,diff,named,inverse]

theorem x_length (D : Tape X l) (r : Reg X l) : (xval D r).length ≤ 1 := by
  cases h : r.x <;> simp [xval,h,named]

def testBits (D : Tape X l) (a b : Addr X) :=
  ScanDigits.compare (d:=d) X.card (ScanDigits.pointBits X.card (coords D)) a b

theorem test_spec (D : Tape (screen n) l) (hn : ∀ i, 1 ≤ n i)
    (a b : Addr (screen n)) :
    (testBits D a b).equal = true ↔ denote D a = denote D b :=
  ScanDigits.compare_correct (fun j i => ScanDigits.screen_coordinate_bound hn (D.cell j).property i) a b

end Grid.Physical
