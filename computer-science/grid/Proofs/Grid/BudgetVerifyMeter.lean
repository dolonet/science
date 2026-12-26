import Grid.BudgetVerifyFormat

/-! Indexed verification over concrete linked lists. Mixed-radix
coordinate queries traverse the list of sides only as far as needed. -/
namespace Grid.BudgetVerify
open Verifier Verifier.Loop

def getMeter {α : Type} : (xs : List α) → Fin xs.length → α × ℕ
  | [], i => Fin.elim0 i
  | a::xs, i => Fin.cases (a,1) (fun j =>
      let q := getMeter xs j
      (q.1,q.2+1)) i

theorem getMeter_eq {α : Type} (xs : List α) (i : Fin xs.length) :
    getMeter xs i = (xs.get i,i.val+1) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [getMeter,Fin.cases_succ,ih,Fin.val_succ]
      rfl

def digitMeter : (sides : List ℕ) → ℕ → Fin sides.length → ℤ × ℕ
  | [], _, i => Fin.elim0 i
  | l::sides, a, i => Fin.cases (((a % l : ℕ) : ℤ)+1,3)
      (fun j => let q := digitMeter sides (a/l) j; (q.1,q.2+3)) i

theorem digitMeter_eq (sides : List ℕ) (a : ℕ) (i : Fin sides.length) :
    digitMeter sides a i = ((Verifier.Loop.digit (sideVector sides) a i).1,3*(i.val+1)) := by
  induction sides generalizing a with
  | nil => exact Fin.elim0 i
  | cons l sides ih =>
    cases i using Fin.cases with
    | zero => simp [digitMeter,Verifier.Loop.digit,sideVector]
    | succ i =>
      have he : sideVector (l::sides) ∘ Fin.succ = sideVector sides := by funext j; rfl
      simp only [digitMeter,Verifier.Loop.digit,Fin.cases_succ,Fin.val_succ,he,ih]
      change (_,3*(i.val+1)+3) = (_,3*(i.val+1+1))
      rw [Nat.mul_add]
      rfl

abbrev OpOn (x : Box) (e : Evidence (volume x.h) (2^volume x.h)) :=
  Op x.sides.length (volume x.h) (2^volume x.h) e.count x.budget.length

def readMeter (x : Box) (e : Evidence (volume x.h) (2^volume x.h)) : OpOn x e → Bool × ℕ
  | .equalDiff i p q =>
    let a := digitMeter x.sides p.1.val i
    let b := digitMeter x.sides p.2.val i
    let c := digitMeter x.sides q.1.val i
    let d := digitMeter x.sides q.2.val i
    (decide (a.1-b.1 = c.1-d.1),a.2+b.2+c.2+d.2+3)
  | .pixel r i => (r.val.testBit i.val,1)
  | .table r => getMeter x.rows (Fin.cast x.full_rows.symm r)
  | .record a j =>
    let p := getMeter e.bits (Fin.cast e.length_eq.symm (address (volume x.h) e.count (a,j)))
    (p.1,p.2+16)
  | .budget j => getMeter x.budget j

theorem readMeter_value (x : Box) (e : Evidence (volume x.h) (2^volume x.h))
    (p : OpOn x e) : (readMeter x e p).1 =
      Verifier.Loop.read (indexed x.h x.budget.get x.rowBit e.get) p := by
  cases p <;> simp only [readMeter,Verifier.Loop.read,indexed,getMeter_eq,digitMeter_eq,Box.h,
    Box.rowBit,Evidence.get]

def portCharge (x : Box) (L : ℕ) :=
  16*(x.sides.length+x.rows.length+x.budget.length+L+1)

theorem readMeter_bound (x : Box) (e : Evidence (volume x.h) (2^volume x.h))
    (p : OpOn x e) : (readMeter x e p).2 ≤ portCharge x e.bits.length := by
  unfold portCharge
  cases p with
  | equalDiff i _ _ =>
    simp only [readMeter,digitMeter_eq]
    have hi := i.isLt
    omega
  | pixel _ _ =>
    dsimp only [readMeter]
    omega
  | table r =>
    simp only [readMeter,getMeter_eq]
    change r.val+1 ≤ _
    have h := r.isLt.trans_le x.full_rows.symm.le
    omega
  | record a j =>
    let i := Fin.cast e.length_eq.symm (address (volume x.h) e.count (a,j))
    have hi := i.isLt
    change (getMeter e.bits i).2+16 ≤ _
    rw [getMeter_eq]
    dsimp only
    omega
  | budget j =>
    simp only [readMeter,getMeter_eq]
    have hj := j.isLt
    omega

def evaluate {I : Type} (read : I → Bool × ℕ) : {a : ℕ} → Gate I a → Bool × ℕ
  | _, .bit i => read i
  | _, .lit v => (v,1)
  | _, .op g p q =>
    let a := evaluate read p
    let b := evaluate read q
    (g a.1 b.1,a.2+b.2+1)

theorem evaluate_value {I : Type} (read : I → Bool × ℕ) {a : ℕ} (p : Gate I a) :
    (evaluate read p).1 = Gate.eval (fun i => (read i).1) p := by
  induction p with
  | bit => rfl
  | lit => rfl
  | op g p q hp hq => simp only [evaluate,Gate.eval,hp,hq]

theorem evaluate_bound {I : Type} (read : I → Bool × ℕ) {a K : ℕ} (p : Gate I a)
    (hK : 1 ≤ K) (h : ∀ i, (read i).2 ≤ K) :
    (evaluate read p).2 ≤ K*a := by
  induction p with
  | bit i => simpa only [evaluate,mul_one] using h i
  | lit v => simpa only [evaluate,mul_one] using hK
  | op g p q hp hq =>
    simp only [evaluate,Nat.mul_add,Nat.mul_one]
    omega

def verifyEvidence (x : Box) (full : Bool) (e : Evidence (volume x.h) (2^volume x.h)) :
    Bool × ℕ :=
  let p := program x.sides.length (volume x.h) (2^volume x.h) e.count x.budget.length full
  let a := evaluate (readMeter x e) p
  (a.1,a.2+4*p.cost+1)

theorem verifyEvidence_value (x : Box) (full : Bool) (e : Evidence (volume x.h) (2^volume x.h)) :
    (verifyEvidence x full e).1 = (x.check full e).1 := by
  simp only [verifyEvidence,evaluate_value,Box.check,verifyIndexed,metered_eq,run,
    decide_eq_true e.bounded,Bool.true_and,readMeter_value]

theorem verifyEvidence_cost (x : Box) (full : Bool) (e : Evidence (volume x.h) (2^volume x.h)) :
    (verifyEvidence x full e).2 ≤
      (portCharge x e.bits.length+4)*work x.sides.length (volume x.h)
        (2^volume x.h) (2^volume x.h) x.budget.length+1 := by
  let p := program x.sides.length (volume x.h) (2^volume x.h) e.count x.budget.length full
  have ha := evaluate_bound (readMeter x e) p
    (K:=portCharge x e.bits.length) (by unfold portCharge; omega)
    (readMeter_bound x e)
  have hc : p.cost = work x.sides.length (volume x.h) (2^volume x.h)
      e.count x.budget.length := program_size _ _ _ _ _ _
  have ha := ha.trans_eq (congrArg (fun k => portCharge x e.bits.length*k) ((Gate.cost_eq p).symm.trans hc))
  have hb := arity_bound (d:=x.sides.length) (n:=volume x.h) (k:=x.budget.length) e.bounded
  have hs : p.cost ≤ work x.sides.length (volume x.h) (2^volume x.h)
      (2^volume x.h) x.budget.length := (program_size _ _ _ _ _ _).trans_le hb
  change (evaluate (readMeter x e) p).2+4*p.cost+1 ≤ _
  rw [Nat.add_mul]
  exact Nat.add_le_add_right
    (Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ hb)) (Nat.mul_le_mul_left _ hs)) _

end Grid.BudgetVerify
