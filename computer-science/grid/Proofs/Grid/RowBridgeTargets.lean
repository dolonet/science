import Grid.RowBridgeMain
import Grid.CircuitRunResult
import Grid.GraphRunSpace

/-! Composition of the framed output with the circuit and graph
generators. Each source writer is replayed with two distinct sinks.
The signed bit stream is a specification of those callbacks. -/
namespace Grid.RowBridge
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

variable {q a r : ℕ}

def circuitSource {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) : Source :=
  fun _ put out => Grid.CircuitRun.writeBinary put P bits p out

def circuitBook {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    Option (List Bool) :=
  bookBits (circuitSource P bits p)

theorem circuitBook_spec {L : List Bool → Prop}
    (P : PolynomialDecider (q := q) (a := a) (r := r) L) (bits : List Bool) (p : Bool) :
    let S := alphabetSize q a
    let n := (bits.map P.encode).length
    let T := clock P.coefficient P.degree n
    let m := gateCount S (band n T) T
    let rs := rows (m+3) (recordsCircuit p (P.deterministic.realizingCircuit (bits.map P.encode) T))
    let B := printedBound (m+3) rs.length
    circuitBook P bits p = some (Grid.BookTape.tape B (m+3) (points (m+3)) rs) := by
  dsimp only [circuitBook]
  exact bookBits_spec _ (fun σ put out => Grid.CircuitRun.writeBinary_correct put P bits p out)
    ((Nat.le_succ _).trans_lt ((control_gate_bound ..).trans_lt (Grid.CircuitRun.capacity_fits ..)))
    (Grid.RowTransfer.circuit_refs p (P.deterministic.realizingCircuit (bits.map P.encode)
      (clock P.coefficient P.degree (bits.map P.encode).length)))

def graphSource {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : Source :=
  fun _ put out => some (Grid.LogGraph.Run.run put M bits out)

def graphBook {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : Option (List Bool) :=
  bookBits (graphSource M bits)

theorem graphBook_spec {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) :
    let n := Grid.LogGraph.vertexCount M bits.length+3
    let xs := Grid.LogGraph.signedRecords M bits.get
    let rs := rows n xs
    let B := printedBound n rs.length
    graphBook M bits = some (Grid.BookTape.tape B n (points n) rs) := by
  dsimp only [graphBook]
  exact bookBits_spec _ (fun σ put out => congrArg some (Grid.LogGraph.Run.run_value put M bits out))
    (Grid.LogGraph.Tape.header_fits M bits)
    (by rw [Grid.LogGraph.signedRecords_eq]; exact Grid.RowTransfer.graph_refs _ _ _)

end Grid.RowBridge
