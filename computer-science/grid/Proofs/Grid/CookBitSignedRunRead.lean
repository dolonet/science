import Grid.CookBitSignedRunWords

/-! A record's six registers occupy consecutive segments. Reading one
register visits all preceding segments in both directions. -/
namespace Grid.Pipeline.Binary
open Complexity.Stream Complexity.CookTableau

def signedFields (f : WordFile) : List (List Bool) :=
  [f .m,f .k,f .j,f .a,f .b,f .c]

def signedFieldIndex : Reg → ℕ
  | .m => 0
  | .k => 1
  | .j => 2
  | .a => 3
  | .b => 4
  | .c => 5

def signedTravelWord : List Bool → ℕ
  | [] => 2
  | _::bs => signedTravelWord bs+2

theorem signedTravelWord_cost (word : List Bool) :
    signedTravelWord word = 2*word.length+2 := by
  induction word with
  | nil => rfl
  | cons _ bs ih => simp only [signedTravelWord,ih,List.length_cons]; omega

def readSignedField : List (List Bool) → ℕ → Scan (List Bool)
  | [], _ => ⟨[],1⟩
  | w::_, 0 => signedCopyWord w
  | w::ws, i+1 =>
    let next := readSignedField ws i
    ⟨next.value,signedTravelWord w+next.visits+1⟩

@[simp] theorem readSignedField_value (ws : List (List Bool)) (i : ℕ) :
    (readSignedField ws i).value = (ws.get? i).getD [] := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => cases i <;> simp [readSignedField,ih]

theorem readSignedField_cost (ws : List (List Bool)) (i : ℕ) (U : ℕ)
    (h : ∀ w ∈ ws, w.length ≤ U) :
    (readSignedField ws i).visits ≤ ws.length*(3*U+3)+1 := by
  induction ws generalizing i with
  | nil => simp [readSignedField]
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self _ _)
    have hn : 0 ≤ ws.length*(3*U+3) := Nat.zero_le _
    cases i with
    | zero =>
      simp only [readSignedField,signedCopyWord_cost,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega
    | succ i =>
      have hi := ih i (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [readSignedField,signedTravelWord_cost,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega

@[simp] theorem signedField_get (f : WordFile) (r : Reg) :
    (readSignedField (signedFields f) (signedFieldIndex r)).value = f r := by
  rw [readSignedField_value]
  cases r <;> rfl

def signedFieldCharge (U : ℕ) := 6*(3*U+3)+1

theorem signedFields_cost (f : WordFile) (r : Reg) (U : ℕ) (h : ∀ r, (f r).length ≤ U) :
    (readSignedField (signedFields f) (signedFieldIndex r)).visits ≤ signedFieldCharge U := by
  apply readSignedField_cost
  intro w hw
  simp only [signedFields,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h _

def signedPackedExpr (f : WordFile) : Expr → Scan (List Bool)
  | .zero => ⟨[],1⟩
  | .one => ⟨[true],1⟩
  | .read r => readSignedField (signedFields f) (signedFieldIndex r)
  | .plus x y =>
    let a := signedPackedExpr f x
    let b := signedPackedExpr f y
    let c := add false a.value b.value
    ⟨c.value,a.visits+b.visits+c.visits+1⟩

@[simp] theorem signedPackedExpr_value (f : WordFile) (e : Expr) :
    (signedPackedExpr f e).value = (signedExpr f e).encode.value := by
  induction e with
  | zero => rfl
  | one => rfl
  | read r => exact signedField_get f r
  | plus x y hx hy => simp only [signedPackedExpr,signedExpr,WordExpr.encode,hx,hy]

theorem signedPackedExpr_cost (f : WordFile) (e : Expr) (U : ℕ)
    (h : ∀ r, (f r).length ≤ U) :
    (signedPackedExpr f e).visits ≤ (signedExpr f e).encode.visits+e.cost*signedFieldCharge U := by
  induction e with
  | zero => exact Nat.le_add_right ..
  | one => exact Nat.le_add_right ..
  | read r =>
    exact (signedFields_cost f r U h).trans (by simp [signedExpr,WordExpr.encode,Expr.cost])
  | plus x y hx hy =>
    simp only [signedPackedExpr,signedExpr,WordExpr.encode,signedPackedExpr_value,Expr.cost,Nat.add_mul,one_mul]
    omega

end Grid.Pipeline.Binary
