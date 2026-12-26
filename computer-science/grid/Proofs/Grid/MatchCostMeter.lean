import Grid.MatchCostLoops
import Grid.MatchCostTable

/-! The table generator charges the finite passes it actually uses.
A primitive operation inspects a bounded binary word or updates a
bounded counter. Translating this charge to bit operations is separate. -/
namespace Grid.MatchCost
open Tripartite
variable {n : ℕ}

def coverMeter (L : List (List (Fin n))) : Bool × ℕ :=
  allScan (fun v => anyScan (fun S => anyScan (fun z => (z == v,1)) S) L) (List.finRange n)

def pointMeter (part : Fin n → Fin 3) (x : Word (Slots n)) : Bool × ℕ :=
  anyScan (fun v => allScan (fun j => (x j == blockPoint part v j,16)) (slots n)) (List.finRange n)

def allowedMeter (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    Bool × ℕ :=
  anyScan (fun S => allScan (fun j =>
    let t := anyScan (fun v => (blockPoint part v j,16)) S
    (!(x j) || t.1,t.2+8)) (slots n)) L

def holeMeter (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    Bool × ℕ :=
  let a := allowedMeter part L x
  let p := pointMeter part x
  (a.1 && !p.1,a.2+p.2+2)

def parityMeter (x : Word (Slots n)) : Bool × ℕ :=
  let p := countScan (fun j => (x j,8)) (slots n)
  (decide (p.1 % 2 = 1),p.2+4)

def bitMeter (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (y : Word (Guarded (Slots n))) : Bool × ℕ :=
  let a := allowedMeter part L (inside y)
  let h := holeMeter part L (inside y)
  let p := parityMeter (inside y)
  ((a.1 && y (.inr false) && y (.inr true)) ||
    (h.1 && (y (.inr false) == p.1) && (y (.inr true) == !p.1)),a.2+h.2+p.2+24)

theorem coverMeter_value (L : List (List (Fin n))) : (coverMeter L).1 = checkCover L := by
  simp only [coverMeter,allScan_value,anyScan_value,checkCover]

theorem pointMeter_value (part : Fin n → Fin 3) (x : Word (Slots n)) :
    (pointMeter part x).1 = checkPoint part x := by
  simp only [pointMeter,allScan_value,anyScan_value,checkPoint]

theorem allowedMeter_value (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    (allowedMeter part L x).1 = checkAllowed part L x := by
  simp only [allowedMeter,allScan_value,anyScan_value,checkAllowed]

theorem holeMeter_value (part : Fin n → Fin 3) (L : List (List (Fin n))) (x : Word (Slots n)) :
    (holeMeter part L x).1 = checkHole part L x := by
  simp only [holeMeter,checkHole,allowedMeter_value,pointMeter_value]

theorem parityMeter_value (x : Word (Slots n)) : (parityMeter x).1 = checkParity x := by
  simp only [parityMeter,countScan_value,checkParity]

theorem bitMeter_value (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (y : Word (Guarded (Slots n))) : (bitMeter part L y).1 = tableBit part L y := by
  simp only [bitMeter,tableBit,allowedMeter_value,holeMeter_value,parityMeter_value]

def coverCharge (n e : ℕ) := (8*e+2)*n+1
def pointCharge (n s : ℕ) := (17*s+2)*n+1
def allowedCharge (e s : ℕ) := (61*s+2)*e+1
def holeCharge (n e s : ℕ) := allowedCharge e s+pointCharge n s+2
def bitCharge (n e s : ℕ) := allowedCharge e s+holeCharge n e s+(9*s+5)+24

theorem coverMeter_bound (L : List (List (Fin n))) (hl : ∀ S ∈ L, S.length ≤ 3) :
    (coverMeter L).2 ≤ coverCharge n L.length := by
  unfold coverMeter coverCharge
  refine (allScan_bound _ _ (K:=8*L.length+1) (fun v _ => ?_)).trans_eq (by simp)
  apply anyScan_bound _ _ (K:=7)
  intro S hs
  have h := anyScan_bound (fun z : Fin n => (z == v,1)) S (K:=1) (fun _ _ => le_rfl)
  have hslen := hl S hs
  omega

theorem pointMeter_bound (part : Fin n → Fin 3) (x : Word (Slots n)) :
    (pointMeter part x).2 ≤ pointCharge n (slots n).length := by
  unfold pointMeter pointCharge
  refine (anyScan_bound _ _ (K:=17*(slots n).length+1) (fun v _ => ?_)).trans_eq (by simp)
  exact allScan_bound _ _ (K:=16) (fun _ _ => le_rfl)

theorem allowedMeter_bound (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (hl : ∀ S ∈ L, S.length ≤ 3) (x : Word (Slots n)) :
    (allowedMeter part L x).2 ≤ allowedCharge L.length (slots n).length := by
  unfold allowedMeter allowedCharge
  apply anyScan_bound _ _ (K:=61*(slots n).length+1)
  intro S hs
  apply allScan_bound _ _ (K:=60)
  intro j _
  have h := anyScan_bound (fun v => (blockPoint part v j,16)) S (K:=16) (fun _ _ => le_rfl)
  dsimp only
  have := hl S hs
  omega

theorem holeMeter_bound (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (hl : ∀ S ∈ L, S.length ≤ 3) (x : Word (Slots n)) :
    (holeMeter part L x).2 ≤ holeCharge n L.length (slots n).length :=
  Nat.add_le_add_right (Nat.add_le_add (allowedMeter_bound part L hl x) (pointMeter_bound part x)) 2

theorem parityMeter_bound (x : Word (Slots n)) :
    (parityMeter x).2 ≤ 9*(slots n).length+5 := by
  have h := countScan_bound (fun j => (x j,8)) (slots n) (K:=8) (fun _ _ => le_rfl)
  dsimp only [parityMeter]
  omega

theorem bitMeter_bound (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (hl : ∀ S ∈ L, S.length ≤ 3) (y : Word (Guarded (Slots n))) :
    (bitMeter part L y).2 ≤ bitCharge n L.length (slots n).length :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (allowedMeter_bound part L hl _) (holeMeter_bound part L hl _))
    (parityMeter_bound _)) 24

def countMeter (part : Fin n → Fin 3) (L : List (List (Fin n))) : ℕ × ℕ :=
  countScan (holeMeter part L) (holeWords n)

theorem countMeter_value (part : Fin n → Fin 3) (L : List (List (Fin n))) :
    (countMeter part L).1 = countHoles part L := by
  simp only [countMeter,countScan_value,holeMeter_value,countHoles]

theorem countMeter_bound (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (hl : ∀ S ∈ L, S.length ≤ 3) :
    (countMeter part L).2 ≤ (holeCharge n L.length (slots n).length+1)*(holeWords n).length+1 :=
  countScan_bound _ _ (fun x _ => holeMeter_bound part L hl x)

def tableRowMeter (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (r : Fin (2^(outputWidth n+2))) : Bool × ℕ :=
  let x := inputRow _ r
  let t := bitMeter part L (Complexity.inside x ∘ numericIndex n)
  (x 0 && x (Fin.last (outputWidth n+1)) && t.1,t.2+8)

def tableMeter (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    (List Bool × ℕ) × ℕ :=
  let c := coverMeter L
  if c.1 then
    let h := countMeter part L
    let t := mapScan (tableRowMeter part L) (List.finRange (2^(outputWidth n+2)))
    ((t.1,budget+h.1),c.2+h.2+t.2+16)
  else (([false,false,false,true],0),c.2+16)

theorem tableMeter_value (part : Fin n → Fin 3) (L : List (List (Fin n))) (budget : ℕ) :
    (tableMeter part L budget).1 =
      (printRows (guardPacked (listed part L budget)),(listed part L budget).2.2) := by
  unfold tableMeter
  simp only [coverMeter_value]
  by_cases h : checkCover L = true
  · rw [if_pos h,listed,if_pos h]
    simp only [mapScan_value,countMeter_value,tableRowMeter,bitMeter_value]
    rfl
  · rw [if_neg h,listed,if_neg h]
    change ([false,false,false,true],0) = (printRows (guardPacked ⟨0,fun _ => true,0⟩),0)
    decide

def tableCharge (n e s rows holes : ℕ) :=
  coverCharge n e + ((holeCharge n e s+1)*holes+1) +
    ((bitCharge n e s+9)*rows+1) + 16

theorem tableMeter_bound (part : Fin n → Fin 3) (L : List (List (Fin n)))
    (hl : ∀ S ∈ L, S.length ≤ 3) (budget : ℕ) :
    (tableMeter part L budget).2 ≤
      tableCharge n L.length (slots n).length (2^(outputWidth n+2)) (holeWords n).length := by
  have hc := coverMeter_bound L hl
  have hh := countMeter_bound part L hl
  have ht := mapScan_bound (tableRowMeter part L) (List.finRange (2^(outputWidth n+2)))
    (K:=bitCharge n L.length (slots n).length+8)
    (fun r _ => Nat.add_le_add_right (bitMeter_bound part L hl _) 8)
  rw [List.length_finRange] at ht
  change (mapScan (tableRowMeter part L) (List.finRange (2^(outputWidth n+2)))).2 ≤
    (bitCharge n L.length (slots n).length+9)*2^(outputWidth n+2)+1 at ht
  simp only [tableMeter,tableCharge]
  split <;> (dsimp only; omega)

end Grid.MatchCost
