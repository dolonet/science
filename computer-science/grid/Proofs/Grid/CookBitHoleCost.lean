import Grid.CookBitMatchingCost

/-! Charges for the binary hole counter and unguarded incidence rows. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost Tripartite ThreeMatching

private theorem index_length (n : ℕ) : (ofNat n).length ≤ n+1 := by
  rw [ofNat_length]
  exact Nat.add_le_add_right (Nat.log2_le_self _) 1

private theorem core_slot_length (w b c : List Bool) (v : Bool)
    {R : ℕ} (hw : w.length ≤ R) (hb : b.length ≤ R) (hc : c.length ≤ R) :
    (slotWord w b c v).value.length ≤ 4*R+11 := by
  have hp := packProduct_length [false,true] c [v]
  have hs := packProduct_length (false :: w) b (packProduct [false,true] c [v]).value
  simp only [List.length_cons,List.length_nil] at hp hs
  unfold slotWord
  dsimp only
  omega

private theorem short_size {n w : ℕ} (h : n < 2^w) (hw : 0 < w) :
    (ofNat n).length ≤ w := by
  rw [ofNat_length]
  by_cases hn : n = 0
  · subst n
    exact hw
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hn).mpr h)

def coreReadPrice (R : ℕ) := slotBitPrice R+wordPrice (4*R+12)+1

theorem coreRead_visits {a : ℕ} (row : Fin (2^(6*codeWidth (3*a)))) (j : Slots (3*a)) :
    (coreRowRead row j).2 ≤ coreReadPrice (rowWordWidth (3*a)) := by
  let R := rowWordWidth (3*a)
  let w := ofNat (codeWidth (3*a))
  let b := ofNat j.1.val
  let c := ofNat j.2.1.val
  let q := slotWord w b c j.2.2
  have hn := Nat.log2_le_self (3*a)
  have hw : w.length ≤ R := (index_length _).trans (by
    dsimp only [R,rowWordWidth,codeWidth]; omega)
  have hb : b.length ≤ R := (index_length _).trans (by
    dsimp only [R,rowWordWidth]; omega)
  have hc : c.length ≤ R := (index_length _).trans (by
    have hh := j.2.1.isLt
    dsimp only [R,rowWordWidth,codeWidth] at *
    omega)
  have hs := innerSlotBit_visits [] w b c j.2.2 (Nat.zero_le _) hw hb hc
  change _ ≤ slotBitPrice R at hs
  have hs' : q.visits ≤ slotBitPrice R :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hs))
  have hrow : (ofNat row.val).length ≤ 4*R+12 :=
    (short_size row.isLt (by unfold codeWidth; omega)).trans (by
      dsimp only [R,rowWordWidth,codeWidth]; omega)
  have hq := (core_slot_length w b c j.2.2 hw hb hc).trans (Nat.le_succ _)
  have hg := (primitives_bounded (ofNat row.val) q.value hrow hq).2.2.2.2.1
  change q.visits+(getBit (ofNat row.val) q.value).visits+1 ≤ coreReadPrice R
  exact Nat.add_le_add_right (Nat.add_le_add hs' hg) 1

private theorem point_cost {a : ℕ} (v : Fin (3*a)) (j : Slots (3*a)) :
    (blockPointBits (ofNat a) (ofNat v.val) (ofNat j.1.val) (ofNat j.2.1.val) j.2.2).visits ≤
      3*wordPrice (rowWordWidth (3*a))+3 := by
  have hn := Nat.log2_le_self (3*a)
  apply blockPointBits_visits
  all_goals
    refine (index_length _).trans ?_
    unfold rowWordWidth
    first | omega | have hh := j.2.1.isLt; unfold codeWidth at hh; omega

def holeRowCharge (n edges : ℕ) :=
  let U := rowWordWidth n
  let R := coreReadPrice U
  let P := 3*wordPrice U+3
  let S := 6*(n+1)
  ((R+3*P+8)*S+2)*edges+1+((R+P+2)*S+2)*n+1+2

theorem bitHoleRow_cost {a : ℕ} (L : List (List (Fin (3*a))))
    (row : Fin (2^(6*codeWidth (3*a)))) (hl : ∀ S ∈ L, S.length ≤ 3) :
    (bitHoleRow L row).2 ≤ holeRowCharge (3*a) L.length := by
  let n := 3*a
  let U := rowWordWidth n
  let R := coreReadPrice U
  let P := 3*wordPrice U+3
  let read := coreRowRead row
  let S := 6*(n+1)
  have hr (j : Slots n) : (read j).2 ≤ R := coreRead_visits row j
  have hs : (slots n).length ≤ S := by
    rw [slots_length]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self n) 1)
  have ha := bitAllowed_bound (ofNat a) (slots n) L read (R:=R) (P:=P) hl
    (fun j _ => hr j) (fun _ _ v _ j _ => point_cost v j)
  have hp := bitPoint_bound (ofNat a) (slots n) (List.finRange n) read (R:=R) (P:=P)
    (fun j _ => hr j) (fun v _ j _ => point_cost v j)
  rw [List.length_finRange] at hp
  have ha' := ha.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right L.length (Nat.add_le_add_right (Nat.mul_le_mul_left (R+3*P+8) hs) 2)) 1)
  have hp' := hp.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right n (Nat.add_le_add_right (Nat.mul_le_mul_left (R+P+2) hs) 2)) 1)
  exact Nat.add_le_add_right (Nat.add_le_add ha' hp') 2

theorem binaryCount_length {α : Type} (inspect : α → Bool × ℕ) (xs : List α) :
    (binaryCount inspect xs).value.length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases h : (inspect x).1
    · simpa [binaryCount,h] using ih.trans (Nat.le_succ _)
    · have ha := add_length true [] (binaryCount inspect xs).value
      simp only [List.length_nil,Nat.zero_max] at ha
      simpa [binaryCount,h] using ha.trans (Nat.add_le_add_right ih 1)

theorem binaryCount_cost {α : Type} (inspect : α → Bool × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ x ∈ xs, (inspect x).2 ≤ K) :
    (binaryCount inspect xs).visits ≤ xs.length*(K+10*xs.length+4)+1 := by
  induction xs with
  | nil => simp [binaryCount]
  | cons a xs ih =>
    have hp := h a (List.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hm : xs.length*(K+10*xs.length+4) ≤ xs.length*(K+10*(xs.length+1)+4) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [show (a :: xs).length = xs.length+1 by simp,Nat.add_mul,one_mul,binaryCount]
    dsimp only
    split
    · have hv := add_visits true [] (binaryCount inspect xs).value
      have hh := binaryCount_length inspect xs
      simp only [List.length_nil,Nat.zero_add] at hv
      dsimp only
      omega
    · dsimp only
      omega

end Grid.Pipeline.Binary
