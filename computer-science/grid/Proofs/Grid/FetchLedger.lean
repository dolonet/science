import Grid.FetchReader

/-! Movement accounting on actual transitions. Rewinding a field
reader costs at most twice the directory length, including the
outward trip. Charge a complete header round trip on each comparison.
The local job counter is separate from movement within a job. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

structure Bill where
  moves : ℕ
  calls : ℕ

def actionBill (P : Port F) (b : Engine) (s : List Bool) : Node X l → Bill
  | .leaf (.check r f) => ⟨0,(requestCall P r f b s).reads⟩
  | .leaf (.equal a c) =>
    let z := BookTape.compareBookInput (d:=d) P.bits a c
    ⟨2*P.bits.length + (z.map ScanDigits.Comparison.moves).getD 0,0⟩
  | _ => ⟨0,0⟩

theorem action_bound (P : Port F) (b : Engine) (s : List Bool)
    (q : Node X l) (h : bounded k (code P q)) :
    (actionBill P b s q).moves ≤ queryMoves P.bits.length k ∧
    (actionBill P b s q).calls ≤ jobCap P.bits.length := by
  cases q with
  | leaf a =>
    cases a with
    | bit x => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | equal a c =>
      obtain ⟨z,he,hc⟩ := moves (k:=k) P a c h
      rw [actionBill]
      simp only [he]
      exact ⟨hc,Nat.zero_le _⟩
    | check r f => exact ⟨Nat.zero_le _,(request_spec P r f b s).2⟩
  | _ => exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def observe (P : Port F) (b : Engine) (q : Node X l) : Machine B → Bill
  | (.ret ..,_) => ⟨0,0⟩
  | (.enter r,s) => match (reload P q r).value with
    | none => ⟨0,0⟩
    | some u => actionBill P b s u

theorem observe_bound (P : Port F) (b : Engine) (q : Node X l)
    (h : bounded k (code P q)) (v : Machine B) :
    (observe P b q v).moves ≤ queryMoves P.bits.length k ∧
    (observe P b q v).calls ≤ jobCap P.bits.length := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [observe]
    split
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · next he => exact action_bound _ _ _ _ (reload_short h he)
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def logAt (P : Port F) (b : Engine) (q : Node X l) (s : List Bool) (t : ℕ) :=
  observe P b q (turns P (act P b) q t (.enter [],s) 0).value

def measure (P : Port F) (b : Engine) (q : Node X l) (s : List Bool) (k : ℕ) : Bill :=
  let T := range (steps P.bits.length k)
  ⟨(issue P (act P b) q s k).reads*(2*P.bits.length) +
    ∑ t in T, (logAt P b q s t).moves, ∑ t in T, (logAt P b q s t).calls⟩

def movement (M g k : ℕ) :=
  reloadCap M g * (2*M) + steps M g * queryMoves M k

theorem measure_bound (P : Port F) (b : Engine) (q : Node X l)
    (s : List Bool) (hh : (code P q).height ≤ i) (h : bounded k (code P q)) :
    (measure P b q s i).moves ≤ movement P.bits.length i k ∧
    (measure P b q s i).calls ≤ steps P.bits.length i * jobCap P.bits.length := by
  have hm := (issue_spec P (act P b) q s hh).2.1
  simp only [measure,movement]
  constructor
  · apply Nat.add_le_add (Nat.mul_le_mul_right _ hm)
    simpa only [card_range,smul_eq_mul] using
      sum_le_card_nsmul (range (steps P.bits.length i)) (fun t => (logAt P b q s t).moves)
        (queryMoves P.bits.length k) (fun t _ => (observe_bound P b q h _).1)
  · simpa only [card_range,smul_eq_mul] using
      sum_le_card_nsmul (range (steps P.bits.length i)) (fun t => (logAt P b q s t).calls)
        (jobCap P.bits.length) (fun t _ => (observe_bound P b q h _).2)

end Grid.Physical.Fetch
