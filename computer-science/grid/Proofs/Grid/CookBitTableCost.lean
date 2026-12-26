import Grid.CookBitHoleCost
import Grid.CookBitMatchingRun

namespace Grid.Pipeline.Binary
open Complexity.CookTableau MatchCost Tripartite ThreeMatching

def coverBitCharge (n edges : ℕ) := ((3*(44*n+6)+2)*edges+2)*n+1

private theorem finite_word {n : ℕ} (u : Fin n) : (ofNat u.val).length ≤ n := by
  rw [ofNat_length]
  exact (Nat.add_le_add_right (Nat.log2_le_self _) 1).trans u.isLt

theorem bitCovered_cost {n : ℕ} (L : List (List (Fin n))) (h : ∀ S ∈ L, S.length ≤ 3) :
    (bitCovered L).2 ≤ coverBitCharge n L.length := by
  unfold bitCovered coverBitCharge
  refine (allScan_bound _ _ (K:=(3*(44*n+6)+2)*L.length+1) ?_).trans_eq (by simp)
  intro v _
  refine (anyScan_bound _ _ (K:=3*(44*n+6)+1) ?_).trans_eq (by rfl)
  intro S hs
  have B : (anyScan (fun u =>
      let q := equal (ofNat u.val) (ofNat v.val)
      (q.value,q.visits)) S).2 ≤ (44*n+5+1)*S.length+1 := by
    apply anyScan_bound _ _ (K:=44*n+5)
    intro u _
    have hu := finite_word u
    have hv := finite_word v
    exact (equal_visits (ofNat u.val) (ofNat v.val)).trans (by omega)
  apply B.trans
  rw [show 44*n+5+1 = 44*n+6 by omega, Nat.mul_comm 3 (44*n+6)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h S hs)) 1

def fullRowCap (n : ℕ) := 1024*(n+1)^6

theorem fullRows_fit (n : ℕ) : 2^(outputWidth n+2) ≤ fullRowCap n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := compact_table_bound (Nat.succ_pos n)
    change 2^(outputWidth (n+1)+2) ≤ 1024*(n+1+1)^6
    change 2^(6*codeWidth (n+1)+2) ≤ 256*(n+1)^6 at h
    rw [outputWidth,pow_add]
    calc
      _ ≤ (256*(n+1)^6)*4 := Nat.mul_le_mul_right 4 h
      _ = 1024*(n+1)^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (Nat.le_succ _) 6)

def bitTableCharge (n edges budgetLength : ℕ) :=
  let R := fullRowCap n
  coverBitCharge n edges + (R*(holeRowCharge n edges+10*R+4)+1) +
    ((guardedRowCharge n edges+1)*R+1) + (10*(budgetLength+R)+2) + 16

theorem bitTable_cost {a : ℕ} (L : List (List (Fin (3*a)))) (budget : List Bool)
    (hl : ∀ S ∈ L, S.length ≤ 3) :
    (bitTable L budget).2 ≤ bitTableCharge (3*a) L.length budget.length := by
  let n := 3*a
  let R := fullRowCap n
  let rows := List.finRange (2^(outputWidth n+2))
  let holes := List.finRange (2^(6*codeWidth n))
  have hr : rows.length ≤ R := by simpa [rows,R] using fullRows_fit n
  have hh : holes.length ≤ R := by
    refine (show holes.length ≤ 2^(outputWidth n+2) by
      simp only [holes,List.length_finRange,outputWidth]
      exact Nat.pow_le_pow_right (by decide) (by omega)).trans (fullRows_fit n)
  have hc := bitCovered_cost L hl
  have hf := (binaryCount_cost (bitHoleRow L) holes
    (K:=holeRowCharge n L.length) (fun row _ => bitHoleRow_cost L row hl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hh (by
      have := Nat.mul_le_mul_left 10 hh
      omega : holeRowCharge n L.length+10*holes.length+4 ≤ holeRowCharge n L.length+10*R+4)) 1)
  have hbits := mapScan_bound (guardedRowBit L) rows (K:=guardedRowCharge n L.length)
    (fun row _ => guardedRowBit_cost L row hl)
  have hb := hbits.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) 1)
  have hlen := (binaryCount_length (bitHoleRow L) holes).trans hh
  have ha := (add_visits false budget (bitHoleCount L).value).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 10 (Nat.add_le_add_left hlen _)) 2)
  unfold bitTable bitTableCharge
  dsimp only
  split
  · change (bitCovered L).2 + (binaryCount (bitHoleRow L) holes).visits+
        (mapScan (guardedRowBit L) rows).2 + (add false budget (bitHoleCount L).value).visits+16 ≤
      coverBitCharge n L.length + (R*(holeRowCharge n L.length+10*R+4)+1) +
        ((guardedRowCharge n L.length+1)*R+1)+(10*(budget.length+R)+2)+16
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hf) hb) ha) 16
  · dsimp only
    apply Nat.add_le_add_right
    exact hc.trans (Nat.le_add_right .. |>.trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

end Grid.Pipeline.Binary
