import Grid.CookCostSerialization

/-! A list-machine cost counts one iteration for inspecting a cell, one
for writing a cell, and one for the terminating inspection. Tagged fields
and index arithmetic remain separate from this list-machine cost. -/
namespace Grid.Complexity.CookTableau

structure Scan (α : Type) where
  value : α
  visits : ℕ

namespace Scan

def get? (xs : List α) (i : ℕ) : Scan (Option α) :=
  match xs, i with
  | [], _ => ⟨none,1⟩
  | x :: _, 0 => ⟨some x,1⟩
  | _ :: xs, i+1 =>
      let next := get? xs i
      ⟨next.value,next.visits+1⟩

@[simp] theorem get?_value (xs : List α) (i : ℕ) :
    (get? xs i).value = xs.get? i := by
  induction xs generalizing i with
  | nil => simp [get?]
  | cons x xs ih => cases i <;> simp [get?,ih]

theorem get?_visits (xs : List α) (i : ℕ) :
    (get? xs i).visits ≤ xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [get?]
  | cons x xs ih =>
    cases i with
    | zero => simp [get?]
    | succ i =>
      simpa [get?] using Nat.add_le_add_right (ih i) 1

def get (xs : List α) (i : Fin xs.length) : Scan α :=
  let step := get? xs i.val
  ⟨step.value.get (by change (get? xs i.val).value.isSome; rw [get?_value,List.get?_eq_get i.isLt]; rfl),step.visits⟩

@[simp] theorem get_value (xs : List α) (i : Fin xs.length) :
    (get xs i).value = xs.get i := by
  simp [get,List.get?_eq_get i.isLt]

theorem get_visits (xs : List α) (i : Fin xs.length) :
    (get xs i).visits ≤ xs.length+1 :=
  get?_visits xs i.val

def bind (xs : List α) (f : α → Scan (List β)) : Scan (List β) :=
  match xs with
  | [] => ⟨[],1⟩
  | x :: xs =>
    let head := f x
    let tail := bind xs f
    ⟨head.value ++ tail.value, head.visits+tail.visits+head.value.length+2⟩

@[simp] theorem bind_value (xs : List α) (f : α → Scan (List β)) :
    (bind xs f).value = xs.bind fun x => (f x).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bind,ih]

theorem bind_visits (xs : List α) (f : α → Scan (List β)) (K L : ℕ)
    (h : ∀ x ∈ xs, (f x).visits ≤ K ∧ (f x).value.length ≤ L) :
    (bind xs f).visits ≤ xs.length*(K+L+2)+1 := by
  induction xs with
  | nil => simp [bind]
  | cons x xs ih =>
    have hh := h x (List.mem_cons_self _ _)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (f x).visits + (bind xs f).visits + (f x).value.length + 2 ≤
      (xs.length+1)*(K+L+2)+1
    rw [Nat.add_mul,one_mul]
    omega

/-- Count creation of an indexed loop's range as one write per index. -/
def each (n : ℕ) (f : Fin n → Scan (List α)) : Scan (List α) :=
  let step := bind (List.finRange n) f
  ⟨step.value,step.visits+n+1⟩

@[simp] theorem each_value (n : ℕ) (f : Fin n → Scan (List α)) :
    (each n f).value = (List.finRange n).bind fun i => (f i).value := by
  simp [each]

theorem each_visits (n : ℕ) (f : Fin n → Scan (List α)) (K L : ℕ)
    (h : ∀ i, (f i).visits ≤ K ∧ (f i).value.length ≤ L) :
    (each n f).visits ≤ n*(K+L+3)+2 := by
  have hh := bind_visits (List.finRange n) f K L (fun i _ => h i)
  rw [List.length_finRange] at hh
  change (bind (List.finRange n) f).visits + n + 1 ≤ n*(K+L+2+1)+2
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Scan
end Grid.Complexity.CookTableau
