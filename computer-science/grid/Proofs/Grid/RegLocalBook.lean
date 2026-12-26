import Grid.RegLocalGraphWrite
import Grid.RegLocalCircuit

/-! The updated callbacks feed the actual two-pass framed writer.
Queries on its output use the existing BookTape head motions. -/
namespace Grid.RegLocal
open Grid.RowBridge Grid.Complexity.Stream

def graphSource {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : Source :=
  fun _ put out => some (Graph.run put M bits out)

theorem graphSource_value {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : graphSource M bits = Grid.RowBridge.graphSource M bits := by
  funext σ put out
  exact congrArg some (Graph.run_value put M bits out)

def graphBook {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : Option (List Bool) :=
  bookBits (graphSource M bits)

theorem graphBook_value {states alphabet : ℕ} (M : Grid.LogGraph.Machine states alphabet)
    (bits : List Bool) : graphBook M bits = Grid.RowBridge.graphBook M bits := by
  rw [graphBook,graphSource_value]
  rfl

variable {q a r : ℕ}

def circuitSource {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) : Source :=
  fun _ put out => Circuit.writeBinary put P bits p out

theorem circuitSource_value {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) : circuitSource P bits p = Grid.RowBridge.circuitSource P bits p := by
  funext σ put out
  exact Circuit.writeBinary_value put P bits p out

def circuitBook {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) : Option (List Bool) :=
  bookBits (circuitSource P bits p)

theorem circuitBook_value {L : List Bool → Prop}
    (P : Grid.TimeCircuit.PolynomialDecider (q := q) (a := a) (r := r) L)
    (bits : List Bool) (p : Bool) : circuitBook P bits p = Grid.RowBridge.circuitBook P bits p := by
  rw [circuitBook,circuitSource_value]
  rfl

inductive Query
  | point (i coordinate : ℕ)
  | length (i : ℕ) (s : Grid.Scan.Side)
  | reference (i : ℕ) (s : Grid.Scan.Side) (j : ℕ)

def Query.run : Query → List Bool → Option Grid.ScanDigits.Access
  | .point i c, bits => Grid.BookTape.readCell bits i c
  | .length i s, bits => Grid.BookTape.readSignLength bits i s
  | .reference i s j, bits => Grid.BookTape.readRef bits i s j

def afterOutput (src : Source) (query : Query) : Option Grid.ScanDigits.Access :=
  (bookBits src).bind query.run

theorem afterOutput_exact (src : Source) (query : Query) {n w : ℕ} {xs : List Record}
    (h : Writes src n w xs) (hn : n < 2^w) (href : Grid.RowTransfer.References n xs) :
    let rs := rows n xs
    afterOutput src query = query.run (Grid.BookTape.tape (printedBound n rs.length) n (points n) rs) := by
  rw [afterOutput,bookBits_spec src h hn href]
  rfl

end Grid.RegLocal
