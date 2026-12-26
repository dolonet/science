import Grid.CookCostComposition

/-! Unsigned little-endian bit words with executable scan costs. Leading
zeroes are permitted. These primitives charge bit reads, writes and
Boolean gates, without charging a natural-number operation as one bit. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat+2*value bs

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_cons (b : Bool) (bs : List Bool) :
    value (b :: bs) = b.toNat+2*value bs := rfl

theorem toNat_bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem value_lt_pow (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb := toNat_bound b
    rw [value_cons,List.length_cons,pow_succ]
    omega

def digit (a b carry : Bool) : Bool × Bool :=
  let ab := xor a b
  (xor ab carry,(a && b) || (carry && ab))

theorem digit_correct (a b carry : Bool) :
    (digit a b carry).1.toNat + 2*(digit a b carry).2.toNat =
      a.toNat+b.toNat+carry.toNat := by
  cases a <;> cases b <;> cases carry <;> decide

private def addStep (a b carry : Bool) (rest : Bool → Scan (List Bool)) : Scan (List Bool) :=
  let d := digit a b carry
  let next := rest d.2
  ⟨d.1 :: next.value,next.visits+10⟩

def add (carry : Bool) : List Bool → List Bool → Scan (List Bool)
  | [], [] => if carry then ⟨[true],2⟩ else ⟨[],1⟩
  | a :: as, [] => addStep a false carry (fun c => add c as [])
  | [], b :: bs => addStep false b carry (fun c => add c [] bs)
  | a :: as, b :: bs => addStep a b carry (fun c => add c as bs)
termination_by xs ys => xs.length+ys.length

theorem add_value (carry : Bool) (xs ys : List Bool) :
    value (add carry xs ys).value = value xs+value ys+carry.toNat := by
  match xs, ys with
  | [], [] => cases carry <;> simp [add]
  | a :: as, [] =>
    rw [add]
    simp only [addStep,value_cons,value_nil]
    rw [add_value]
    have h := digit_correct a false carry
    simp only [Bool.toNat_false] at h
    simp only [value_nil]
    omega
  | [], b :: bs =>
    rw [add]
    simp only [addStep,value_cons,value_nil]
    rw [add_value]
    have h := digit_correct false b carry
    simp only [Bool.toNat_false] at h
    simp only [value_nil]
    omega
  | a :: as, b :: bs =>
    rw [add]
    simp only [addStep,value_cons]
    rw [add_value]
    have h := digit_correct a b carry
    omega
termination_by xs.length+ys.length

theorem add_visits (carry : Bool) (xs ys : List Bool) :
    (add carry xs ys).visits ≤ 10*(xs.length+ys.length)+2 := by
  match xs, ys with
  | [], [] => cases carry <;> simp [add]
  | a :: as, [] =>
    have h := add_visits (digit a false carry).2 as []
    simp only [add,addStep,List.length_cons,List.length_nil] at h ⊢
    omega
  | [], b :: bs =>
    have h := add_visits (digit false b carry).2 [] bs
    simp only [add,addStep,List.length_cons,List.length_nil] at h ⊢
    omega
  | a :: as, b :: bs =>
    have h := add_visits (digit a b carry).2 as bs
    simp only [add,addStep,List.length_cons] at h ⊢
    omega
termination_by xs.length+ys.length

theorem add_length (carry : Bool) (xs ys : List Bool) :
    (add carry xs ys).value.length ≤ max xs.length ys.length+1 := by
  match xs, ys with
  | [], [] => cases carry <;> simp [add]
  | a :: as, [] =>
    have h := add_length (digit a false carry).2 as []
    simp only [add,addStep,List.length_cons,List.length_nil,Nat.max_zero] at h ⊢
    omega
  | [], b :: bs =>
    have h := add_length (digit false b carry).2 [] bs
    simp only [add,addStep,List.length_cons,List.length_nil,Nat.zero_max] at h ⊢
    omega
  | a :: as, b :: bs =>
    have h := add_length (digit a b carry).2 as bs
    simp only [add,addStep,List.length_cons] at h ⊢
    omega
termination_by xs.length+ys.length

end Grid.Pipeline.Binary
