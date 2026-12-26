import Grid.WriterRunLoops

/-! Replay the graph producer at its record boundary. In particular the
nested counters still test all ordered pairs of configurations locally,
including tests that emit nothing. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Grid.Complexity.Stream
variable {states alphabet : ℕ}

def next (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : Option Record :=
  if RegLocal.Graph.check M x L i j then
    some (.graph,load L.vertices.val.val 0 0 i.val j.val 0)
  else none

theorem next_spec (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) :
    next M x L i j = nextRecord M x.get i j := by
  simp only [next, nextRecord, RegLocal.Graph.check_value, L.vertices.property]

def replay (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) : Replay :=
  fun _ use s => do
    let v := L.vertices.val.val
    let s ← use s (.start,load v 0 0 0 0 0)
    let s ← over (fun u i => use u (.guard,load v 0 i.val 0 0 0))
      (L.guards.property ▸ L.guards.val.isLt) s
    let u := (firstWord M x.length L).val.val
    let s ← use s (.ends,load v 0 0 u 0 0)
    let hv := L.vertices.property ▸ L.vertices.val.isLt
    over (fun s i => over (fun s j => (next M x L i j).elim (some s) (use s)) hv s) hv s

theorem replays (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) :
    Replays (replay M x L) (signedRecords M x.get) := by
  intro σ use s
  simp only [replay, over_spec, next_spec, L.vertices.property, (firstWord M x.length L).property]
  simp only [signedRecords, preamble, Nat.add_zero, sinkLabel, fold_append, List.foldlM_cons]
  rw [← List.map_coe_finRange]
  simp only [List.map_map, fold_map, Function.comp_apply, fold_filter, orderedPairs, fold_flat,
    Bind.bind, nodeEquiv, Equiv.coe_fn_mk, Option.bind_assoc]

def run {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (out : σ) : Option σ :=
  let L := prepare M x
  WriterRun.writeBook (replay M x L) L.cells.val.val put out

theorem run_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (out : σ) :
    run put M x out = RowBridge.writeBook (RegLocal.graphSource M x) put out := by
  dsimp only [run]
  rw [(prepare M x).cells.property]
  exact realize _ _ _ _ _ (replays M x _) (fun _ put out => congrArg some (RegLocal.Graph.streams put M x out))
    (cells_fit M x.length) (by rw [signedRecords_eq]; exact Grid.RowTransfer.graph_refs _ _ _) put out

def book (M : Machine states alphabet) (x : List Bool) : Option (List Bool) :=
  (run (fun acc b => b :: acc) M x []).map List.reverse

theorem book_value (M : Machine states alphabet) (x : List Bool) :
    book M x = RegLocal.graphBook M x := by
  rw [book, run_value]
  rfl

end Grid.WriterRun.Graph
