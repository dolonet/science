import Grid.VerifierLoopCorrect

/-! Eager operational cost for the indexed program.
The four coordinate reads, two subtractions and equality comparison are
charged separately. Other leaves are a single literal or indexed bit.
Every binary gate is evaluated even when one operand would suffice.
-/
namespace Grid.Verifier.Loop
open Gate
variable {d n N r k a : ℕ}

def readUnits : Op d n N r k → ℕ
  | .equalDiff .. => 7
  | .pixel .. | .table .. | .record .. | .budget .. => 1

def execute (z : Arrays d n N r k) :
    {a : ℕ} → Gate (Op d n N r k) a → Bool × ℕ
  | _, .bit i => (read z i,readUnits i)
  | _, .lit v => (v,1)
  | _, .op g p q =>
    let x := execute z p
    let y := execute z q
    (g x.1 y.1,x.2+y.2+1)

theorem execute_spec (z : Arrays d n N r k) (p : Gate (Op d n N r k) a) :
    (execute z p).1 = eval (read z) p ∧ (execute z p).2 ≤ 7*a := by
  induction p with
  | bit i => cases i <;> simp [execute,eval,readUnits]
  | lit v => simp [execute,eval]
  | op g p q hp hq =>
    simp only [execute,eval,hp.1,hq.1,true_and]
    omega

/-- All the size polynomials use just addition and multiplication. -/
def doubleFold (n a : ℕ) := foldSize n (foldSize n a)

def ruleWork (d n : ℕ) :=
  let D := foldSize d 1
  let A := doubleFold n (doubleFold n (D+2)+2)
  let F := foldSize n (foldSize n D+4)
  A + 2*foldSize n 3 + doubleFold n 1 + doubleFold n (2*F+7) + 4

def hitWork (d n : ℕ) :=
  let C := foldSize n (foldSize d 1 + 2)
  doubleFold n (foldSize n (2*C+5)+2)

def work (d n N r k : ℕ) :=
  1+4*k+2*k^2 + foldSize r (ruleWork d n) +
   foldSize N (foldSize r (hitWork d n)+2) + 2

theorem program_size (d n N r k : ℕ) (full : Bool) :
    (program d n N r k full).cost = work d n N r k := by
  rw [cost_eq]
  simp only [le_count,work,ruleWork,hitWork,doubleFold,foldSize]
  ring

def metered (z : Arrays d n N r k) (full : Bool) : Bool × ℕ :=
  if r ≤ N then
    let u := execute z (program d n N r k full)
    (u.1,u.2+1)
  else (false,1)

theorem metered_eq (z : Arrays d n N r k) (full : Bool) :
    (metered z full).1 = run z full := by
  unfold metered run
  split
  · rename_i h
    simpa only [decide_eq_true h,Bool.true_and] using
      (execute_spec z (program d n N r k full)).1
  · rename_i h
    simp [h]

theorem fold_mono {a b x y : ℕ} (h : a ≤ b) (t : x ≤ y) :
    foldSize a x ≤ foldSize b y :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_right t _)) _

theorem arity_bound (h : r ≤ N) : work d n N r k ≤ work d n N N k := by
  unfold work
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (fold_mono h le_rfl) _)
      (fold_mono le_rfl (Nat.add_le_add_right (fold_mono h le_rfl) _))) _

theorem metered_bound (z : Arrays d n N r k) (full : Bool) :
    (metered z full).2 ≤ 7*work d n N N k + 1 := by
  unfold metered
  split
  · rename_i h
    have hu := (execute_spec z (program d n N r k full)).2
    have hh := program_size d n N r k full
    rw [cost_eq] at hh
    have hw := hu.trans (Nat.mul_le_mul_left 7 hh.le)
    exact Nat.add_le_add_right (hw.trans (Nat.mul_le_mul_left 7 (arity_bound h))) 1
  · exact Nat.le_add_left ..

end Grid.Verifier.Loop
