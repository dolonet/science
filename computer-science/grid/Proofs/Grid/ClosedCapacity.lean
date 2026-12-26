import Grid.ClosedGraphArithmetic
import Grid.WriterRunTargets

/-! Capacity facts for the actual bootstrap allocation. They compare the
closed registers with the layout and BookTape resource lemmas used by
the existing semantic writers. -/
namespace Grid.Closed
open CircuitRun CircuitTape Complexity.Stream

namespace Macro

theorem bootstrap_digits (input : List Bool) :
    let bits := countInput input [false,true]
    littleValue bits = input.length+2 ∧ bits.length = (input.length+2).size := by
  dsimp only
  have hv : littleValue (countInput input [false,true]) = input.length+2 := by
    simp [countInput_spec,littleValue,Nat.add_comm]
  have hl := countInput_fits input [false,true] (by decide)
  have hr := Nat.size_le.mpr (littleValue_lt (countInput input [false,true]))
  rw [hv] at hl hr
  exact ⟨hv,Nat.le_antisymm hl hr⟩

end Macro

private theorem size_two (n : ℕ) : 1 ≤ (n+2).size := Nat.size_pos.mpr (by omega)

theorem bookWord_fits (k n : ℕ) (xs : List Record) (hn : n < 2^k)
    (hx : xs.length ≤ 2^(k+2)) : n+(xs.bind rawRecord).length+5 < 2^(k+5) := by
  have ht := Grid.RowBridge.rows_at_most_twice n xs
  simp only [RowBridge.rows,List.length_map] at ht
  rw [pow_add] at hx
  rw [pow_add]
  change _ < 2^k*32
  have h := Nat.two_pow_pos k
  omega

namespace Graph
open LogGraph

theorem allocation_margin (M : LogGraph.Machine q a) (length : ℕ) :
    Tape.wordBits M length+5 ≤ scale M*(length+2).size := by
  have he : logWidth length = (length+2).size := by
    rw [← BudgetVerify.binaryWidth_eq, BudgetVerify.binaryWidth, if_neg (by omega)]
    rfl
  unfold Tape.wordBits labelBits scale
  rw [he]
  have H := Nat.mul_le_mul_right (2*(q+M.factor+1)+14) (size_two length)
  simp only [one_mul] at H
  nlinarith only [H,size_two length]

theorem header_fits (M : LogGraph.Machine q a) (input : List Bool) :
    let n := vertexCount M input.length+3
    let rs := signedRecords M input.get
    n+(rs.bind rawRecord).length+5 < 2^(scale M*(input.length+2).size) := by
  dsimp only
  exact (bookWord_fits _ _ _ (LogGraph.Run.cells_fit M input.length) (RowBridge.graph_records_fit M input)).trans_le
    (Nat.pow_le_pow_right (by decide) (allocation_margin M input.length))

end Graph

namespace Circuit
open TimeCircuit

theorem allocation_margin {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
    (length : ℕ) : capacity (alphabetSize q a) P.coefficient P.degree length+5 ≤ scale P*(length+2).size := by
  let S := alphabetSize q a
  let c := binarySize (scaleConstant S P.coefficient P.degree)
  have h₁ := Nat.size_le_size (show length+1 ≤ length+2 by omega)
  have h₂ := size_two length
  calc
    _ = (2*P.degree+2)*(length+1).size+(c+12) := by simp [capacity,c,S,Nat.add_assoc]
    _ ≤ (2*P.degree+2)*(length+2).size+(c+12)*(length+2).size :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.le_mul_of_pos_right _ h₂)
    _ ≤ _ := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      simp [scale,c,S]
      omega

theorem header_fits {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
    (input : List Bool) (polarity : Bool) :
    let n := input.length
    let S := alphabetSize q a
    let T := clock P.coefficient P.degree n
    let m := gateCount S (Complexity.CookTableau.band n T) T
    let rs := recordsCircuit polarity (P.deterministic.realizingCircuit (input.map P.encode) T)
    m+3+(rs.bind rawRecord).length+5 < 2^(scale P*(input.length+2).size) := by
  let n := input.length
  let S := alphabetSize q a
  let T := clock P.coefficient P.degree n
  let m := gateCount S (Complexity.CookTableau.band n T) T
  let rs := recordsCircuit polarity (P.deterministic.realizingCircuit (input.map P.encode) T)
  let w := capacity S P.coefficient P.degree n
  change m+3+(rs.bind rawRecord).length+5 < 2^(scale P*(n+2).size)
  have hk : m+4 < 2^w := (control_gate_bound S P.coefficient P.degree n).trans_lt (capacity_fits S P.coefficient P.degree n)
  have hm : m+3 < 2^w := by omega
  have he : (input.map P.encode).length = n := List.length_map ..
  have he' : clock P.coefficient P.degree (input.map P.encode).length = T := congrArg (clock P.coefficient P.degree) he
  have hw : capacity S P.coefficient P.degree (input.map P.encode).length = w := congrArg (capacity S P.coefficient P.degree) he
  have hr := RowBridge.circuit_records_fit P input polarity
  dsimp only at hr
  change (recordsCircuit polarity (P.deterministic.realizingCircuit (input.map P.encode)
    (clock P.coefficient P.degree (input.map P.encode).length))).length ≤
      2^(capacity S P.coefficient P.degree (input.map P.encode).length+2) at hr
  rw [hw] at hr
  have hR : (recordsCircuit polarity (P.deterministic.realizingCircuit (input.map P.encode)
    (clock P.coefficient P.degree (input.map P.encode).length))).length = rs.length :=
    congrArg (fun t => (recordsCircuit polarity (P.deterministic.realizingCircuit (input.map P.encode) t)).length) he'
  have hbook := bookWord_fits w (m+3) rs hm (hR ▸ hr)
  exact hbook.trans_le (Nat.pow_le_pow_right (by decide) (allocation_margin P n))

end Circuit
end Grid.Closed
