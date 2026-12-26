import Grid.MatchCostRun
import Mathlib.Tactic.GCongr

/-! A polynomial bound in the length of the serialized input, including
the scan of its variable-address bits and the complete printed result. -/
namespace Grid.MatchCost
open ThreeMatching Tripartite
open Complexity.ThreeSAT

def maxSide (N : ℕ) := 6*N*(N+1)
def maxVertices (N : ℕ) := 3*maxSide N
def maxRows (N : ℕ) := 1024*(1+maxVertices N)^6
def maxBudget (N : ℕ) := maxSide N + 256*(1+maxVertices N)^6

def solveCharge (N : ℕ) :=
  edgeCharge N (maxSide N) +
    tableCharge (maxVertices N) ((maxSide N)^3) (6*(maxVertices N+1)) (maxRows N) (maxRows N) +
    16*((maxSide N)^3+1)+4*maxRows N+16*(maxBudget N+2)

def totalCharge (N : ℕ) := inputCharge N+solveCharge N

private theorem scale {k N : ℕ} (h : k ≤ N) : 6*k*(k+1) ≤ maxSide N := by
  unfold maxSide
  gcongr

private theorem charge_mono {k l a b : ℕ} (hk : k ≤ l) (ha : a ≤ b) :
    edgeCharge k a ≤ edgeCharge l b := by
  unfold edgeCharge trialCharge
  gcongr

private theorem table_mono {n v e f s t rows R holes H : ℕ}
    (hn : n ≤ v) (he : e ≤ f) (hs : s ≤ t) (hr : rows ≤ R) (hh : holes ≤ H) :
    tableCharge n e s rows holes ≤ tableCharge v f t R H := by
  unfold tableCharge coverCharge bitCharge holeCharge allowedCharge pointCharge
  gcongr

private theorem pow_lower (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_comm _ 2,two_mul]
    omega

private theorem log_bound (n : ℕ) : codeWidth n ≤ n+1 := by
  cases n with
  | zero => decide
  | succ n =>
    exact (pow_lower _).trans ((Nat.le_log2 (by omega : n+1 ≠ 0)).mp le_rfl) |>.trans
      (Nat.le_succ _)

private theorem full_rows_bound (n : ℕ) : 2^(outputWidth n+2) ≤ 1024*(1+n)^6 := by
  cases n with
  | zero => decide
  | succ n =>
    unfold outputWidth
    have h := compact_table_bound (Nat.succ_pos n)
    rw [show 6*codeWidth (n+1)+2+2 = (6*codeWidth (n+1)+2)+2 by rfl,pow_add]
    calc
      _ ≤ (256*(n+1)^6)*4 := Nat.mul_le_mul_right _ h
      _ = 1024*(n+1)^6 := by ring
      _ ≤ 1024*(1+(n+1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem solveMeter_bound (cs : List RawClause) {N : ℕ} (hk : cs.length ≤ N) :
    (solveMeter cs).2 ≤ solveCharge N := by
  let F := inputFormula cs
  let L := setLists (edgeMeter F).1
  let v := 3*width F
  have ha : width F ≤ maxSide N := (width_bound F).trans (scale hk)
  have hv : v ≤ maxVertices N := Nat.mul_le_mul_left _ ha
  have he : (edgeMeter F).1.length ≤ (maxSide N)^3 := by
    rw [edgeMeter_value]
    exact (accepted_length F).trans (Nat.pow_le_pow_left ha 3)
  have hl : ∀ S ∈ L, S.length ≤ 3 := fun S hs => le_of_eq (setLists_row_length _ S hs)
  have hL : L.length ≤ (maxSide N)^3 := by
    rw [show L.length = (edgeMeter F).1.length from setLists_length _]
    exact he
  have hs : (slots v).length ≤ 6*(maxVertices N+1) := by
    rw [slots_length]
    exact Nat.mul_le_mul_left _ ((log_bound v).trans (Nat.succ_le_succ hv))
  have hr : 2^(outputWidth v+2) ≤ maxRows N :=
    (full_rows_bound v).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hv 1) 6))
  have hh : (holeWords v).length ≤ maxRows N := by
    rw [holeWords_length]
    exact (Nat.pow_le_pow_right (by decide) (by unfold outputWidth; omega)).trans hr
  have hb₀ : max 1 (18*cs.length*(cs.length+1)) ≤ 1+maxVertices N := by
    apply max_le (Nat.le_add_right ..)
    have h := Nat.mul_le_mul_left 3 (scale hk)
    rw [show 3*(6*cs.length*(cs.length+1)) = 18*cs.length*(cs.length+1) by ring] at h
    exact h.trans (Nat.le_add_left _ _)
  have hB := generated_row_bounds F
  have hb : (generatedRow F).2.2 ≤ maxBudget N :=
    hB.2.trans (Nat.add_le_add (scale hk)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb₀ 6)))
  have ht : (generatedRowBits F).length ≤ maxRows N :=
    hB.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb₀ 6))
  have hbSize : (generatedRow F).2.2.size ≤ maxBudget N+1 :=
    Nat.size_le.mpr (hb.trans_lt (Nat.lt_of_succ_le ((Nat.le_succ _).trans (pow_lower (maxBudget N+1)))))
  have hprint : printCharge (generatedRowBits F).length (generatedRow F).2.2 ≤
      4*maxRows N+16*(maxBudget N+2) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hbSize))
  have hfinal : (tableMeter blockPart L (width F)).1 = (generatedRowBits F,(generatedRow F).2.2) := solveMeter_value cs
  have hTable := (tableMeter_bound blockPart L hl (width F)).trans (table_mono hv hL hs hr hh)
  have hEdge := (edgeMeter_bound F).trans (charge_mono hk ha)
  change (edgeMeter F).2 + (tableMeter blockPart L (width F)).2 +
      16*((edgeMeter F).1.length+1) +
      printCharge (tableMeter blockPart L (width F)).1.1.length
        (tableMeter blockPart L (width F)).1.2 ≤ _
  rw [hfinal]
  unfold solveCharge
  dsimp only
  omega

theorem serialized_time_bound (bits : List Bool) :
    (printed bits).2 ≤ totalCharge bits.length := by
  unfold printed runMeter totalCharge
  split
  · exact Nat.le_add_right ..
  · rename_i cs hs
    have h := input_length hs
    exact Nat.add_le_add_left (solveMeter_bound cs (by omega)) _

end Grid.MatchCost
