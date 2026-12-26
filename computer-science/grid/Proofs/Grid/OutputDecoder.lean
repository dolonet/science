import Grid.PipelineTable
import Grid.MatchCostBits

/-! Reading the emitted row instance. The budget has little-endian
digits terminated by a sign token. The remaining bits are the table.
Its positive power-of-two length determines the row width. -/
namespace Grid.Pipeline
open MatchCost ThreeMatching Complexity ThreeSAT CookTableau

def little : List Bool → ℕ
  | [] => 0
  | b::bs => 2 * little bs + b.toNat

theorem little_spec (m n : ℕ) (h : n < 2 ^ m) :
    little ((List.finRange m).map fun i => n.testBit i.val) = n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    rfl
  | succ m ih =>
    rw [pow_succ] at h
    rw [List.finRange_succ_eq_map,List.map_cons,List.map_map,little]
    simp only [Function.comp_def,Fin.val_zero,Nat.testBit_zero,Fin.val_succ,Nat.testBit_succ,
      ih (n/2) (by omega)]
    by_cases h : n%2=1 <;> simp [h] <;> omega

theorem little_budget (n : ℕ) : little (budgetWord n) = n :=
  little_spec _ _ (Nat.lt_size_self n)

def splitOutput : List Bool → Option (List Bool × List Bool)
  | true :: true :: rest => some ([],rest)
  | false :: b :: rest => (splitOutput rest).map (fun v => (b :: v.1,v.2))
  | _ => none

theorem split_encoded (digits rest : List Bool) :
    splitOutput (encodeTokens (digits.map Token.digit ++ [.sign true]) ++ rest) =
    some (digits,rest) := by
  induction digits with
  | nil => rfl
  | cons b digits ih =>
    change splitOutput (false :: b ::
      (encodeTokens (digits.map Token.digit ++ [.sign true]) ++ rest)) = _
    rw [splitOutput,ih]; rfl

def readOutput (bits : List Bool) : Option (ℕ × List Bool × ℕ) :=
  (splitOutput bits).map (fun v => (v.2.length.size-1,v.2,little v.1))

theorem printed_roundtrip (bits : List Bool) (k n : ℕ) (hn : bits.length = 2^n) :
    readOutput (printInstance (bits,k)) = some (n,bits,k) := by
  simp [readOutput,printInstance,split_encoded,little_budget,hn,Nat.size_pow]

theorem bind_read (bits : List Bool) (k n : ℕ) (hn : bits.length = 2^n) :
    (some (printInstance (bits,k))).bind readOutput = some (n,bits,k) :=
  printed_roundtrip bits k n hn

theorem decode_row (F : Formula m k) :
    (some (printInstance (generatedRowBits F,(generatedRow F).2.2))).bind readOutput =
      some ((generatedRow F).1,generatedRowBits F,(generatedRow F).2.2) := by
  have ht : (generatedRowBits F).length = 2^(generatedRow F).1 := by
    rw [generatedRowBits,List.length_map,List.length_finRange]
  exact bind_read (generatedRowBits F) (generatedRow F).2.2 (generatedRow F).1 ht

theorem output_table (C : ClauseStream) :
    let F := parsed C
    (printed (transmit C)).1.bind readOutput =
      some ((generatedRow F).1,generatedRowBits F,(generatedRow F).2.2) := by
  intro F
  rw [(printed_stream C).1]
  exact decode_row (parsed C)

end Grid.Pipeline
