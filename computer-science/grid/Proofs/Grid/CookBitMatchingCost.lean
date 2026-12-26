import Grid.CookBitMatchingTable

namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost Tripartite ThreeMatching

private theorem word_fits {n w : ℕ} (h : n < 2^w) (hw : 0 < w) :
    (ofNat n).length ≤ w := by
  rw [ofNat_length]
  by_cases hn : n = 0
  · subst n
    exact hw
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hn).mpr h)

private theorem data_word (n : ℕ) : (ofNat n).length ≤ n+1 := by
  rw [ofNat_length]
  exact Nat.add_le_add_right (Nat.log2_le_self n) 1

def rowWordWidth (n : ℕ) := 6*(n+1)+6

private theorem slot_words (n : ℕ) (j : Slots n) :
    (ofNat (codeWidth n)).length ≤ rowWordWidth n ∧
    (ofNat j.1.val).length ≤ rowWordWidth n ∧
    (ofNat j.2.1.val).length ≤ rowWordWidth n := by
  have hn := Nat.log2_le_self n
  have h₁ := data_word (codeWidth n)
  have h₂ := data_word j.1.val
  have h₃ := data_word j.2.1.val
  unfold rowWordWidth
  unfold codeWidth at *
  omega

private theorem bitPoint_price (a : ℕ) (v : Fin (3*a)) (j : Slots (3*a)) :
    (blockPointBits (ofNat a) (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2).visits ≤
      3*wordPrice (rowWordWidth (3*a))+3 := by
  obtain ⟨_,hb,hc⟩ := slot_words (3*a) j
  apply blockPointBits_visits _ _ _ _ _ _ _ hb hc
  · have hs := data_word a
    unfold rowWordWidth
    omega
  · have hs := data_word v.val
    unfold rowWordWidth
    omega

private theorem guardedRow_word {n : ℕ} (row : Fin (2^(outputWidth n+2))) :
    (ofNat row.val).length ≤ rowWordWidth n := by
  have h := word_fits row.isLt (by omega : 0 < outputWidth n+2)
  have hl := Nat.log2_le_self n
  unfold outputWidth codeWidth at h
  unfold rowWordWidth
  omega

private theorem guardedRead_price {a : ℕ} (row : Fin (2^(outputWidth (3*a)+2))) (j : Slots (3*a)) :
    (guardedRowRead row j).2 ≤ slotBitPrice (rowWordWidth (3*a)) := by
  obtain ⟨hw,hb,hc⟩ := slot_words (3*a) j
  exact innerSlotBit_visits _ _ _ _ _ (guardedRow_word row) hw hb hc

def guardedRowCharge (n edges : ℕ) :=
  let U := rowWordWidth n
  let R := slotBitPrice U
  let P := 3*wordPrice U+3
  let slotsUpper := 6*(n+1)
  4*wordPrice U+((R+3*P+8)*slotsUpper+2)*edges+1+
    ((R+P+2)*slotsUpper+2)*n+1+(R+1)*slotsUpper+2+12

theorem guardedRowBit_cost {a : ℕ} (L : List (List (Fin (3*a))))
    (row : Fin (2^(outputWidth (3*a)+2))) (hl : ∀ S ∈ L, S.length ≤ 3) :
    (guardedRowBit L row).2 ≤ guardedRowCharge (3*a) L.length := by
  let n := 3*a
  let U := rowWordWidth n
  let R := slotBitPrice U
  let P := 3*wordPrice U+3
  let read := guardedRowRead row
  let S := 6*(n+1)
  have hr (j : Slots n) : (read j).2 ≤ R := guardedRead_price row j
  have hs : (slots n).length ≤ S := by
    rw [slots_length]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self n) 1)
  have ha := bitAllowed_bound (ofNat a) (slots n) L read (R:=R) (P:=P) hl
    (fun j _ => hr j) (fun _ _ v _ j _ => bitPoint_price a v j)
  have hp := bitPoint_bound (ofNat a) (slots n) (List.finRange n) read (R:=R) (P:=P)
    (fun j _ => hr j) (fun v _ j _ => bitPoint_price a v j)
  have ht := countScan_bound read (slots n) (K:=R) (fun j _ => hr j)
  rw [List.length_finRange] at hp
  have ha' := ha.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right L.length (Nat.add_le_add_right (Nat.mul_le_mul_left (R+3*P+8) hs) 2)) 1)
  have hp' := hp.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right n (Nat.add_le_add_right (Nat.mul_le_mul_left (R+P+2) hs) 2)) 1)
  have ht' := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (R+1) hs) 1)
  have hword := guardedRow_word row
  have hk (j : ℕ) (hj : j ≤ 6*codeWidth n+3) :
      (getBit (ofNat row.val) (ofNat j)).visits ≤ wordPrice U := by
    have hlen := data_word j
    have hg := Nat.log2_le_self n
    have hd : (ofNat j).length ≤ U := by
      dsimp only [U,rowWordWidth]
      unfold codeWidth at hj
      omega
    exact (primitives_bounded _ _ hword hd).2.2.2.2.1
  have h₁ : (getBit (ofNat row.val) []).visits ≤ wordPrice U :=
    (primitives_bounded _ _ hword (show ([] : List Bool).length ≤ U from Nat.zero_le _)).2.2.2.2.1
  have h₂ := hk (outputWidth n+1) (by unfold outputWidth; omega)
  have h₃ := hk (6*codeWidth n+1) (by omega)
  have h₄ := hk (6*codeWidth n+2) (by omega)
  unfold guardedRowBit guardedRowCharge bitParity
  dsimp only
  change (getBit (ofNat row.val) []).visits+
    (getBit (ofNat row.val) (ofNat (outputWidth n+1))).visits+
    (getBit (ofNat row.val) (ofNat (6*codeWidth n+1))).visits+
    (getBit (ofNat row.val) (ofNat (6*codeWidth n+2))).visits+
    (bitAllowed (ofNat a) (slots n) L read).2+
    (bitPoint (ofNat a) (slots n) (List.finRange n) read).2+
    ((countScan read (slots n)).2+1)+12 ≤
    4*wordPrice U+((R+3*P+8)*S+2)*L.length+1+
    ((R+P+2)*S+2)*n+1+(R+1)*S+2+12
  omega

end Grid.Pipeline.Binary
