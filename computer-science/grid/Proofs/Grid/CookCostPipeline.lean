import Grid.CookCostTableau
import Grid.PipelineTable

/-! Charges for the actual big-endian token format consumed by the
matching pipeline. Tag writes and digit iterations are counted;
compilation of bounded address arithmetic to tape operations is separate. -/
namespace Grid.Pipeline
open Complexity.ThreeSAT Complexity.CookTableau MatchCost

def scanPrefix : ℕ → ℕ → List Token → Scan (List Token)
  | 0, _, rest => ⟨rest,1⟩
  | w+1, n, rest =>
    let next := scanPrefix w (n/2) (.digit (decide (n%2 = 1)) :: rest)
    ⟨next.value,next.visits+3⟩

@[simp] theorem scanPrefix_value (w n : ℕ) (rest : List Token) :
    (scanPrefix w n rest).value = prefixDigits w n rest := by
  induction w generalizing n rest with
  | zero => rfl
  | succ w ih => simp [scanPrefix,prefixDigits,ih]

theorem scanPrefix_visits (w n : ℕ) (rest : List Token) :
    (scanPrefix w n rest).visits = 3*w+1 := by
  induction w generalizing n rest with
  | zero => rfl
  | succ w ih =>
    simp only [scanPrefix,ih]
    omega

def scanPutLit (x : Literal n) (rest : List Token) : Scan (List Token) :=
  let step := scanPrefix (n.size+1) x.1.val (.sign x.2 :: rest)
  ⟨step.value,step.visits+1⟩

@[simp] theorem scanPutLit_value (x : Literal n) (rest : List Token) :
    (scanPutLit x rest).value = putLit x rest := by
  simp [scanPutLit,putLit]

theorem scanPutLit_visits (x : Literal n) (rest : List Token) :
    (scanPutLit x rest).visits = 3*n.size+5 := by
  simp only [scanPutLit,scanPrefix_visits]
  omega

def scanPutAll : List (Clause n) → Scan (List Token)
  | [] => ⟨[],1⟩
  | c :: tail =>
    let rest := scanPutAll tail
    let third := scanPutLit c.2.2 rest.value
    let second := scanPutLit c.2.1 third.value
    let first := scanPutLit c.1 second.value
    ⟨first.value,rest.visits+third.visits+second.visits+first.visits+1⟩

@[simp] theorem scanPutAll_value (cs : List (Clause n)) :
    (scanPutAll cs).value = putAll cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [scanPutAll,putAll,ih]

theorem scanPutAll_visits (cs : List (Clause n)) :
    (scanPutAll cs).visits = cs.length*(9*n.size+16)+1 := by
  induction cs with
  | nil => simp [scanPutAll]
  | cons c cs ih =>
    simp only [scanPutAll,scanPutLit_visits,ih,List.length_cons,Nat.succ_mul]
    omega

def scanTransmit (out : ClauseStream) : Scan (List Bool) :=
  let tokens := scanPutAll out.clauses
  let bits := Scan.bind tokens.value (fun t => ⟨t.bits,2⟩)
  ⟨bits.value,tokens.visits+bits.visits⟩

@[simp] theorem scanTransmit_value (out : ClauseStream) :
    (scanTransmit out).value = transmit out := by
  simp [scanTransmit,transmit,encodeTokens]

def transmitCharge (clauses arity : ℕ) : ℕ :=
  clauses*(27*arity.size+52)+2

theorem scanTransmit_visits (out : ClauseStream) :
    (scanTransmit out).visits ≤ transmitCharge out.clauses.length out.variableCount := by
  have hb := Scan.bind_visits (scanPutAll out.clauses).value (fun t => ⟨t.bits,2⟩)
    2 2 (fun t _ => by cases t <;> exact ⟨le_rfl,le_rfl⟩)
  rw [scanPutAll_value,put_length] at hb
  unfold scanTransmit transmitCharge
  dsimp only
  rw [scanPutAll_visits]
  have h := Nat.add_le_add_left hb (out.clauses.length*(9*out.variableCount.size+16)+1)
  rw [scanPutAll_value]
  exact h.trans_eq (by ring)
end Grid.Pipeline
