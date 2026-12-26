import Grid.CookCostBorrow

namespace Grid.Pipeline.Binary
open Complexity.CookTableau (Scan)

def multiply : List Bool → List Bool → Scan (List Bool)
  | [], _ => ⟨[],1⟩
  | b :: bs, ys =>
    let tail := multiply bs ys
    let shifted := false :: tail.value
    if b then
      let out := add false shifted ys
      ⟨out.value,tail.visits+out.visits+3⟩
    else ⟨shifted,tail.visits+3⟩

theorem multiply_value (xs ys : List Bool) :
    value (multiply xs ys).value = value xs*value ys := by
  induction xs with
  | nil => simp [multiply]
  | cons b bs ih =>
    cases b <;> simp only [multiply,Bool.false_eq_true,if_false,if_true,add_value,value_cons,
      Bool.toNat_false,Bool.toNat_true,Nat.zero_add,Nat.add_zero,ih] <;> ring

theorem multiply_length (xs ys : List Bool) :
    (multiply xs ys).value.length ≤ 2*xs.length+ys.length+1 := by
  induction xs with
  | nil => simp [multiply]
  | cons b bs ih =>
    rw [multiply]
    split
    · have h := add_length false (false :: (multiply bs ys).value) ys
      simp only [List.length_cons] at h ⊢
      omega
    · simp only [List.length_cons]
      omega

theorem multiply_visits (xs ys : List Bool) :
    (multiply xs ys).visits ≤ xs.length*(20*(xs.length+ys.length)+15)+1 := by
  induction xs with
  | nil => simp [multiply]
  | cons b bs ih =>
    have hm : bs.length*(20*(bs.length+ys.length)+15) ≤
        bs.length*(20*(bs.length+1+ys.length)+15) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [multiply]
    rw [show (b :: bs).length = bs.length+1 by simp,Nat.add_mul,one_mul]
    split
    · have h := add_visits false (false :: (multiply bs ys).value) ys
      have hl := multiply_length bs ys
      simp only [List.length_cons] at h
      dsimp only
      omega
    · dsimp only
      omega

end Grid.Pipeline.Binary
