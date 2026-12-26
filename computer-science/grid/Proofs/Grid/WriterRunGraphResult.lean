import Grid.WriterRunBoot
import Grid.WriterRunGraphDriver
import Grid.WriterRunGraphStart
import Grid.WriterRunGraphEdge

/-! From input-length scan to the actual BookTape bits for the graph
reduction, with the same scope invariant on both replays. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Grid.Complexity.Stream Program
variable {states alphabet : ℕ}

def graphRecords (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) :
    Book.Replay (RowBridge.adapterWidth (wordBits M x.length)) :=
  let W := RowBridge.adapterWidth (wordBits M x.length)
  replayProgram M x L (by dsimp only [W,RowBridge.adapterWidth]; omega)
    (retag W (firstProgram M x.length L)) (fun a b => retag W (checkProgram M x L a b))

theorem graphRecords_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) :
    Book.Replays (graphRecords M x L) (signedRecords M x.get) := by
  refine replayProgram_value M x L (by unfold RowBridge.adapterWidth; omega) _ _ ?_ ?_
  · rw [retag_value,firstProgram_value]
  · intro a b
    rw [retag_value,checkProgram_value]

theorem graphRecords_within (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) :
    Book.Fits (graphRecords M x L) 53 := by
  refine replayProgram_within M x L (by unfold RowBridge.adapterWidth; omega) _ _ 21 ?_ ?_
  · apply widen (retag_within (firstProgram_within M x.length L))
    unfold RowBridge.adapterWidth
    omega
  · intro a b
    apply widen (retag_within (checkProgram_within M x L a b))
    unfold RowBridge.adapterWidth
    omega

def fromLayout {σ : Type} (M : Machine states alphabet) (x : List Bool) (regs : Layout M x.length)
    (put : Put σ) (s : σ) : Program (RowBridge.adapterWidth (wordBits M x.length)) (Option σ) :=
  Book.run (graphRecords M x regs) (RegLocal.word _ regs.cells.val.val) put s

private theorem wideCells (M : Machine states alphabet) (x : List Bool) :
    vertexCount M x.length+3 < 2^RowBridge.adapterWidth (wordBits M x.length) :=
  (cells_fit M x.length).trans_le (Nat.pow_le_pow_right (by decide) (by unfold RowBridge.adapterWidth; omega))

private theorem fromLayout_value {σ : Type} (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (put : Put σ) (s : σ) :
    (fromLayout M x L put s).value = RowBridge.writeBook (RegLocal.graphSource M x) put s := by
  let rs := signedRecords M x.get
  let W := RowBridge.adapterWidth (wordBits M x.length)
  let n := vertexCount M x.length+3
  have hw : wordBits M x.length ≤ W := by dsimp only [W,RowBridge.adapterWidth]; omega
  have hn : (RegLocal.word W L.cells.val.val).value = n := by
    rw [L.cells.property]
    exact RegLocal.word_value (wideCells M x)
  have cap := adapterCapacity n (wordBits M x.length) rs (cells_fit M x.length) (RowBridge.graph_records_fit M x)
  have hfile (r : Record) (hr : r ∈ rs) (i : Reg) : r.2 i < 2^W :=
    ((signed_row_reduction M x.get).1.1 r hr i).trans_lt (Nat.size_le.mp
      ((instanceScale_bits M x.get).trans (by dsimp only [W,RowBridge.adapterWidth,wordBits]; omega)))
  have hf (r : Record) (hr : r ∈ rs) : fitsStack W r := widenedFitsStack hw (exact_stack_bits M x.get r hr)
  rw [fromLayout,Book.run_value _ _ _ _ rs (graphRecords_value M x L) (by rwa [hn]) hfile hf,hn]
  have hr : Replays (fun σ next u => (graphRecords M x L σ (fun _ => []) (fun s r => .done (next s r)) u).value) rs :=
    fun σ next u => graphRecords_value M x L σ (fun _ => []) (fun s r => .done (next s r)) u
  exact realize _ _ n (wordBits M x.length) rs hr
    (fun _ put out => congrArg some (RegLocal.Graph.streams put M x out)) (cells_fit M x.length)
    (by dsimp only [rs,n]; rw [signedRecords_eq]; exact Grid.RowTransfer.graph_refs _ _ _) put s

theorem fromLayout_within {σ : Type} (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (put : Put σ) (s : σ) :
    Within (fromLayout M x L put s) (107*RowBridge.adapterWidth (wordBits M x.length)+56) := by
  apply Book.run_within _ _ _ _ (signedRecords M x.get) (graphRecords_value M x L) 53 (graphRecords_within M x L)
  rw [L.cells.property,RegLocal.word_value (wideCells M x)]
  exact adapterCapacity _ _ _ (cells_fit M x.length) (RowBridge.graph_records_fit M x)

def fromLength {σ : Type} (M : Machine states alphabet) (x : List Bool) (put : Put σ) (s : σ)
    (n : {n : ℕ // n = x.length}) : Program 0 (Option σ) :=
  retag 0 <| (n.property ▸ layoutProgram M n.val : Program (wordBits M x.length) (Layout M x.length)).thenDo
    (fun regs => retag (wordBits M x.length) (fromLayout M x regs put s))

def execute {σ : Type} (M : Machine states alphabet) (x : List Bool) (put : Put σ) (s : σ) :
    Program 0 (Option σ) := (readLength x).thenDo (fromLength M x put s)

theorem execute_value {σ : Type} (M : Machine states alphabet) (x : List Bool) (put : Put σ) (s : σ) :
    (execute M x put s).value = RowBridge.writeBook (RegLocal.graphSource M x) put s := by
  simp only [execute,value_then,fromLength,retag_value]
  exact fromLayout_value M x _ put s

theorem execute_within {σ : Type} (M : Machine states alphabet) (x : List Bool) (put : Put σ) (s : σ) :
    Within (execute M x put s) (107*RowBridge.adapterWidth (wordBits M x.length)+56+2*x.length.size+1) := by
  apply then_within
  · exact widen (readLength_within x) (by omega)
  · have H (q : {n : ℕ // n = x.length}) : Within (fromLength M x put s q)
      (107*RowBridge.adapterWidth (wordBits M x.length)+56) := by
      obtain ⟨n,hn⟩ := q
      subst n
      apply retag_within
      apply then_within
      · apply widen (layoutProgram_within M x.length)
        unfold RowBridge.adapterWidth
        omega
      · exact retag_within (fromLayout_within M x _ put s)
    exact widen (H _) (by omega)

def bits (M : Machine states alphabet) (x : List Bool) : Option (List Bool) :=
  ((execute M x (fun acc b => b::acc) []).value).map List.reverse

theorem bits_value (M : Machine states alphabet) (x : List Bool) : bits M x = RegLocal.graphBook M x := by
  rw [bits,execute_value]
  rfl

end Grid.WriterRun.Graph
