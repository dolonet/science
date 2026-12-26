import Grid.GreedyRunCapture
import Grid.ApproxRunSmall

/-! A bounded list is represented by a finite control state. Its code
is a little-endian binary word ending in a distinguished high one. -/
namespace Grid.GreedyRun.Small
open ApproxRun

def wordCode : List Bool → ℕ
  | [] => 1
  | b::bs => 2*wordCode bs+b.toNat

def wordRead : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,k => if k ≤ 1 then [] else (decide (k%2 = 1))::wordRead n (k/2)

theorem code_pos (bits : List Bool) : 0 < wordCode bits := by
  induction bits with
  | nil => decide
  | cons b bs ih => simp only [wordCode]; omega

theorem code_bound (bits : List Bool) : wordCode bits < 2^(bits.length+1) := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    have h : b.toNat ≤ 1 := by cases b <;> decide
    simp only [wordCode,List.length_cons,pow_succ]
    omega

theorem read_code (bits : List Bool) (n : ℕ) (H : bits.length ≤ n) :
    wordRead n (wordCode bits) = bits := by
  induction bits generalizing n with
  | nil => cases n <;> rfl
  | cons b bs ih =>
    cases n with
    | zero => simp at H
    | succ n =>
      have hp := code_pos bs
      have hh : bs.length ≤ n := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using H
      cases b
      · have he : ¬ 2*wordCode bs+0 ≤ 1 := by omega
        have hmod : ¬ (2*wordCode bs+0)%2 = 1 := by omega
        have hd : (2*wordCode bs+0)/2 = wordCode bs := by omega
        simp only [wordCode,Bool.toNat_false,wordRead,if_neg he,decide_eq_false hmod,hd,ih n hh]
      · have he : ¬ 2*wordCode bs+1 ≤ 1 := by omega
        have hmod : (2*wordCode bs+1)%2 = 1 := by omega
        have hd : (2*wordCode bs+1)/2 = wordCode bs := by omega
        simp only [wordCode,Bool.toNat_true,wordRead,if_neg he,hmod,decide_True,hd,ih n hh]

abbrev Word (n : ℕ) := Fin (2^(n+1))

def pack (n : ℕ) (bits : List Bool) (H : bits.length ≤ n) : Word n :=
  ⟨wordCode bits,(code_bound bits).trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ H))⟩

def nilWord (n : ℕ) : Word n := pack n [] (Nat.zero_le _)

def pushWord (v : Word n) (b : Bool) : Option (Word n) :=
  let k := 2*v.val+b.toNat
  if h : k < 2^(n+1) then some ⟨k,h⟩ else none

theorem push_packed (n : ℕ) (bits : List Bool) (b : Bool) (H : (b::bits).length ≤ n) :
    pushWord (pack n bits (by simp only [List.length_cons] at H; omega)) b = some (pack n (b::bits) H) := by
  unfold pushWord
  exact dif_pos (pack n (b::bits) H).isLt

def popWord (v : Word n) : Option (Bool × Word n) :=
  if v.val ≤ 1 then none
  else some (decide (v.val%2=1),⟨v.val/2,(Nat.div_le_self _ _).trans_lt v.isLt⟩)

theorem pop_packed (n : ℕ) (bits : List Bool) (b : Bool) (H : (b::bits).length ≤ n) :
    popWord (pack n (b::bits) H) = some (b,pack n bits (by simp only [List.length_cons] at H; omega)) := by
  have hp := code_pos bits
  cases b
  · have he : ¬ 2*wordCode bits+0 ≤ 1 := by omega
    have hm : ¬ (2*wordCode bits+0)%2 = 1 := by omega
    have hd : (2*wordCode bits+0)/2 = wordCode bits := by omega
    simp only [popWord,pack,wordCode,Bool.toNat_false,if_neg he,decide_eq_false hm,hd]
  · have he : ¬ 2*wordCode bits+1 ≤ 1 := by omega
    have hm : (2*wordCode bits+1)%2 = 1 := by omega
    have hd : (2*wordCode bits+1)/2 = wordCode bits := by omega
    simp only [popWord,pack,wordCode,Bool.toNat_true,if_neg he,hm,decide_True,hd]

theorem lookup_size (C : Catalogue) (bits out : List Bool) (H : (lookup bits C).1 = some out) :
    out.length ≤ tableVolume C := by
  induction C with
  | nil => simp [lookup] at H
  | cons a C ih =>
    obtain ⟨a,b⟩ := a
    simp only [lookup] at H
    simp only [tableVolume,List.map_cons,List.sum_cons]
    split at H
    · injection H with H
      rw [← H]
      exact Nat.le_add_right ..
    · exact (ih H).trans (Nat.le_add_left ..)

end Grid.GreedyRun.Small
