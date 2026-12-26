import Grid.StackController

/-! Term tests on the input directory. Both scans are tail calls.
Each invocation of a supplied cell reader contributes one access,
including the repeated suffix scan for duplicate removal. -/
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

structure Meter (α : Type) where
  value : α
  reads : ℕ

def findRef (a : ℕ → ℕ) (v : ℕ) : ℕ → ℕ → Bool → ℕ → Meter Bool
  | _,0,b,u => ⟨b,u⟩
  | k,m+1,b,u => findRef a v (k+1) m (b || decide (v = a k)) (u+1)

theorem findRef_spec (a : ℕ → ℕ) (v k m : ℕ) (b : Bool) (u : ℕ) :
    findRef a v k m b u = ⟨b || Wire.contains a v k m, u+m⟩ := by
  induction m generalizing k b u with
  | zero => simp [findRef,Wire.contains]
  | succ m ih =>
    rw [findRef,ih,Wire.contains,Bool.or_assoc,show u+1+m=u+(m+1) by omega]

def validRows (a c : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Bool → ℕ → Meter Bool
  | _,0,b,u => ⟨b,u⟩
  | k,m+1,b,u =>
    let z := findRef c (a k) 0 t false (u+1)
    validRows a c t (k+1) m (b && !z.value) z.reads

theorem validRows_spec (a c : ℕ → ℕ) (t k m : ℕ) (b : Bool) (u : ℕ) :
    validRows a c t k m b u = ⟨b && conflict a c t k m,u+m*(t+1)⟩ := by
  induction m generalizing k b u with
  | zero => simp [validRows,conflict]
  | succ m ih =>
    simp only [validRows,findRef_spec,Bool.false_or,ih,conflict,Bool.and_assoc]
    congr 1
    ring

def counted (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Meter ℕ
  | c,_,0,u => ⟨c,u⟩
  | c,k,m+1,u =>
    let z := findRef a (a k) (k+1) m false (u+1)
    counted a (if z.value then c else c+1) (k+1) m z.reads

theorem counted_spec (a : ℕ → ℕ) (c k m u : ℕ) :
    (counted a c k m u).value = accumulate a c k m ∧
      (counted a c k m u).reads ≤ u+m*m := by
  induction m generalizing c k u with
  | zero => simp [counted,accumulate]
  | succ m ih =>
    simp only [counted,findRef_spec,Bool.false_or,accumulate]
    refine ⟨(ih _ _ _).1, (ih _ _ _).2.trans ?_⟩
    nlinarith

def testRow (P : Port F) (t : Fin l.length) :=
  validRows (rawVal P t .pos) (rawVal P t .neg) (rawLen P t .neg) 0 (rawLen P t .pos) true 2

def entries (P : Port F) (u : Link X l) (s : Side) :=
  let z := originAt u s
  counted (readVal P z s) 0 0 (readLen P z s) 1

theorem testRow_spec (P : Port F) (t : Fin l.length) :
    (testRow P t).value = validTerm P t ∧ (testRow P t).reads ≤ 2+B*(B+1) := by
  have hh (s) : rawLen P t s ≤ B := by
    rw [rawLen,P.valid,BookTape.book_sign_length]
    exact F.length t s
  simp only [testRow,validRows_spec,Bool.true_and]
  exact ⟨rfl,Nat.add_le_add_left (Nat.mul_le_mul (hh _) (Nat.succ_le_succ (hh _))) _⟩

theorem entries_spec (P : Port F) (u : Link X l) (s : Side) :
    (entries P u s).value = Wire.size P u s ∧ (entries P u s).reads ≤ 1+B*B := by
  have hh := (readLen_eq P (originAt u s) s).trans_le (F.length_bound _ _)
  exact ⟨(counted_spec _ _ _ _ _).1,
    (counted_spec _ _ _ _ _).2.trans (Nat.add_le_add_left (Nat.mul_le_mul hh hh) _)⟩

end Grid.Physical.Dispatch
