import Grid.RowBridgeComplexity
import Grid.FetchTargets

/-! A common destination for the three source simulations. The raw
width test applies before pruning. The charged decision interpreter
runs on exactly the bits written by the reduction. -/
namespace Grid.DirectoryReduction
open Physical Physical.Wire Physical.Fetch RowTransfer RowBridge Complexity.Stream

def Output (src : Source) (p q w : ℕ) (Y : Prop) : Prop :=
  ∃ (n B : ℕ) (rs : List (Grid.BookTape.RawRow n))
      (hs : Sized B rs) (hn : 0 < n) (hb : n ≤ B) (hr : rs.length ≤ B),
    let T := asPort hs hn hb hr
    let a := signedMethod p q
    bookBits src = some T.bits ∧
    (∀ t ∈ rs, t.1.length ≤ p ∧ t.2.length ≤ q ∧ t.1.length+t.2.length ≤ w) ∧
    (∀ m, Decision T (mode a) (searchAt a m) Y) ∧
    Decision T (mode a) (invAt a) Y ∧ Decision T (mode a) (dictAt a) Y

theorem upgrade (src : Source) {n B p q w : ℕ} {Y : Prop} {xs : List Record}
    (hr : References n xs) (hs : Syntax p q w xs)
    (h : IsRecognitionOutput src n B (rows n xs) p q Y) :
    Output src p q w Y := by
  obtain ⟨hl,hn,hb,ht,he,ha,hi,hd⟩ := h
  exact ⟨n,B,_,hl,hn,hb,ht,he,raw_syntax hr hs,
    fun m => decision _ (ha m),decision _ hi,decision _ hd⟩

theorem from_graph {s a : ℕ} (M : LogGraph.Machine s a) (x : List Bool) :
    Output (graphSource M x) 1 1 2 (LogGraph.Accepts M x.get) := by
  have H := graph_recognition_output M x
  dsimp only at H
  rw [LogGraph.signedRecords_eq] at H
  exact upgrade _ (graph_refs _ _ _) (graph_widths _ _ _) H

theorem from_circuit {s a r : ℕ} {L : List Bool → Prop}
    (P : TimeCircuit.PolynomialDecider (q:=s) (a:=a) (r:=r) L) (x : List Bool) (p : Bool) :
    Output (circuitSource P x p) (if p then 2 else 1) (if p then 1 else 2) 3 (L x) :=
  upgrade _ (circuit_refs _ _) (circuit_widths _ _) (circuit_recognition_output P x p)

open Pipeline.Binary Complexity.CookTableau
variable {s a : ℕ}

def signed (P : ListedMachine s a) (zero one : Fin a) (x : List Bool) (T : ℕ) :=
  asSource (runSignedPackedSource P zero one x T).value

theorem signed_writes (P : ListedMachine s a) (zero one : Fin a) (x : List Bool) (T : ℕ) :
    let out := emit P zero one x T
    let n := out.variableCount + out.clauses.length
    Writes (signed P zero one x T) (n+3) ((n+4).size+6) (recordsFormula out.formula) := by
  dsimp only
  rw [signed,runSignedPackedSource_value,compileSignedInput_value]
  intro σ put v; rfl

theorem from_tableau (P : ListedMachine s a) (zero one : Fin a) (x : List Bool) (T : ℕ) :
    Output (signed P zero one x T) 2 2 3
      (¬∃ t ≤ T, P.toMachine.acceptsAt (inputSymbols zero one x) t) := by
  let out := emit P zero one x T
  let n := out.variableCount + out.clauses.length
  have hw : n+3 < 2^((n+4).size+6) :=
    Nat.size_le.mp ((Nat.size_le_size (show n+3 ≤ n+4 by omega)).trans (Nat.le_add_right ..))
  exact upgrade _ (formula_refs out.formula) (formula_widths out.formula)
    (as_recognition_input _ (signed_writes P zero one x T) (by omega) hw
      (formula_refs out.formula) (runSignedPackedSource_recognition P zero one x T).2)

end Grid.DirectoryReduction
