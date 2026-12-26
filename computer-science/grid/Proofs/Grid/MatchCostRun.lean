import Grid.MatchCostMeter

/-! Composition from serialized binary input to a table and budget.
The cost charges input scans, compaction, candidate checks, incidence
construction, the table and hole passes, and output scans. -/
namespace Grid.MatchCost
open ThreeMatching Tripartite
open Complexity.ThreeSAT
variable {m k : ℕ}

def inputCharge (N : ℕ) := 16*(N+1)

/-- Each candidate decodes three labels, with at most three list lookups
in the compact variable list. The clause case also looks up at most
three original literals. The other cases inspect fixed state or padding
fields. A list advance and a bounded-word operation each get a unit. -/
def trialCharge (k : ℕ) := 64*(k+1)

def edgeMeter (F : Formula m k) : List (Triple (width F)) × ℕ :=
  let U := compact (occurrences F)
  let r := filterScan (fun p => (trial F U.1 (compact_occurrences F) p,trialCharge k))
    (candidates (width F))
  (r.1,U.2+r.2+24*(k+1)^2)

theorem edgeMeter_value (F : Formula m k) : (edgeMeter F).1 = accepted F := by
  simp only [edgeMeter,filterScan_value,accepted]

def edgeCharge (k a : ℕ) :=
  4*(3*k+1)^2+((trialCharge k+1)*a^3+1)+24*(k+1)^2

theorem edgeMeter_bound (F : Formula m k) :
    (edgeMeter F).2 ≤ edgeCharge k (width F) := by
  have hc := compact_budget F
  have hr := filterScan_bound
    (fun p => (trial F (compact (occurrences F)).1 (compact_occurrences F) p,trialCharge k))
    (candidates (width F)) (K:=trialCharge k) (fun _ _ => le_rfl)
  rw [candidates_length] at hr
  exact Nat.add_le_add_right (Nat.add_le_add hc hr) _

def budgetWord (b : ℕ) : List Bool :=
  (List.finRange b.size).map (fun i => b.testBit i.val)

def printInstance (o : List Bool × ℕ) : List Bool :=
  encodeTokens ((budgetWord o.2).map Token.digit ++ [.sign true]) ++ o.1

def printCharge (rows budget : ℕ) := 4*rows+16*(budget.size+1)

def solveMeter (cs : List RawClause) : (List Bool × ℕ) × ℕ :=
  let F := inputFormula cs
  let E := edgeMeter F
  let T := tableMeter blockPart (setLists E.1) (width F)
  (T.1,E.2+T.2+16*(E.1.length+1)+printCharge T.1.1.length T.1.2)

theorem solveMeter_value (cs : List RawClause) :
    (solveMeter cs).1 =
      (generatedRowBits (inputFormula cs),(generatedRow (inputFormula cs)).2.2) := by
  dsimp only [solveMeter]
  rw [tableMeter_value,edgeMeter_value]
  change (rowBits (inputFormula cs),(guardedListed (inputFormula cs)).2.2) = _
  rw [rowBits_eq,guardedListed_eq]

def runMeter (bits : List Bool) : Option (List Bool × ℕ) × ℕ :=
  match parseBits bits with
  | none => (none,inputCharge bits.length)
  | some cs =>
    let r := solveMeter cs
    (some r.1,inputCharge bits.length+r.2)

def printed (bits : List Bool) : Option (List Bool) × ℕ :=
  let o := runMeter bits
  (o.1.map printInstance,o.2)

theorem runMeter_exact {bits : List Bool} {cs : List RawClause} (h : parseBits bits = some cs) :
    (runMeter bits).1 = some (generatedRowBits (inputFormula cs),(generatedRow (inputFormula cs)).2.2) := by
  simp only [runMeter,h,solveMeter_value]

theorem printed_exact {bits : List Bool} {cs : List RawClause} (h : parseBits bits = some cs) :
    (printed bits).1 = (run bits).map printInstance := by
  simp only [printed,run_exact h,runMeter_exact h]

end Grid.MatchCost
