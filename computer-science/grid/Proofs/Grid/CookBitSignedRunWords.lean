import Grid.CookBitSignedCost

/-! Binary registers and charged copying for the signed record preparer. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau

def signedCountTo : ℕ → Scan (List Bool)
  | 0 => ⟨[],1⟩
  | n+1 =>
    let step := signedCountTo n
    let next := add true step.value []
    ⟨next.value,step.visits+next.visits+2⟩

@[simp] theorem signedCountTo_value (n : ℕ) : value (signedCountTo n).value = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signedCountTo,add_value,ih]

theorem signedCountTo_length (n : ℕ) : (signedCountTo n).value.length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := add_length true (signedCountTo n).value []
    simp only [signedCountTo,List.length_nil,Nat.max_zero] at h ⊢
    omega

theorem signedCountTo_cost (n : ℕ) :
    (signedCountTo n).visits ≤ n*(10*n+4)+1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have ha := add_visits true (signedCountTo n).value []
    have hl := signedCountTo_length n
    have hm : n*(10*n+4) ≤ n*(10*(n+1)+4) :=
      Nat.mul_le_mul_left n (by omega)
    simp only [signedCountTo,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
    simp only [List.length_nil,Nat.add_zero] at ha
    omega

/-- Read and copy each bit while returning along the word's old cells. -/
def signedCopyWord : List Bool → Scan (List Bool)
  | [] => ⟨[],1⟩
  | b::bs =>
    let step := signedCopyWord bs
    ⟨b::step.value,step.visits+3⟩

@[simp] theorem signedCopyWord_value (w : List Bool) : (signedCopyWord w).value = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [signedCopyWord,ih]

theorem signedCopyWord_cost (w : List Bool) : (signedCopyWord w).visits = 3*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [signedCopyWord,ih,List.length_cons]; omega

/-- Drop the unused highest bits, charging a read and a return at every digit. -/
def tightSignedWord : List Bool → Scan (List Bool)
  | [] => ⟨[],1⟩
  | b::bs =>
    let step := tightSignedWord bs
    let word := if b || !step.value.isEmpty then b :: step.value else []
    ⟨word,step.visits+4⟩

theorem tightSignedWord_cost (w : List Bool) : (tightSignedWord w).visits = 4*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [tightSignedWord,ih,List.length_cons]; omega

theorem tightSignedWord_value_and_width (w : List Bool) :
    value (tightSignedWord w).value = value w ∧
    ((tightSignedWord w).value = [] ∨
      2^((tightSignedWord w).value.length-1) ≤ value (tightSignedWord w).value) := by
  induction w with
  | nil => exact ⟨rfl,Or.inl rfl⟩
  | cons b bs ih =>
    let t := (tightSignedWord bs).value
    have hv : value t = value bs := ih.1
    have hword : (tightSignedWord (b::bs)).value =
        if b || !t.isEmpty then b::t else [] := rfl
    rw [hword]
    cases ht : t with
    | nil =>
      have hz : value bs = 0 := by rw [← hv,ht]; rfl
      cases b <;> simp [hz,value_cons]
    | cons x xs =>
      have h := ih.2
      change t = [] ∨ 2^(t.length-1) ≤ value t at h
      rw [ht] at h hv
      have hl : 2^xs.length ≤ value (x::xs) := by simpa using h
      simp only [List.isEmpty_cons,Bool.not_false,Bool.or_true,ite_true,List.cons_ne_nil,
        false_or,List.length_cons,Nat.add_sub_cancel,Nat.succ_sub_one,pow_succ,value_cons] at hl hv ⊢
      omega

@[simp] theorem tightSignedWord_value (w : List Bool) :
    value (tightSignedWord w).value = value w := (tightSignedWord_value_and_width w).1

@[simp] theorem tightSignedWord_length (w : List Bool) :
    (tightSignedWord w).value.length = (value w).size := by
  let t := (tightSignedWord w).value
  have hv : value t = value w := tightSignedWord_value w
  have h := (tightSignedWord_value_and_width w).2
  change t = [] ∨ 2^(t.length-1) ≤ value t at h
  change t.length = (value w).size
  rw [← hv]
  refine Nat.le_antisymm ?_ (Nat.size_le.mpr (value_lt_pow t))
  rcases h with he|hl
  · simp [he]
  · by_contra! hlt
    exact (not_lt_of_ge hl) (Nat.size_le.mp (by omega))

end Grid.Pipeline.Binary
