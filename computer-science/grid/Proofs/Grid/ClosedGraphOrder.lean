import Grid.ClosedGraphSweeps

/-! The two physical counters enumerate precisely the existing
ordered configuration records, with the established preamble. -/
namespace Grid.Closed.Graph
open Register Complexity.Stream LogGraph

def graphReplay (M : LogGraph.Machine q a) (bits : List Bool) : List Record :=
  let m := vertexCount M bits.length
  startEvent m ++ replayPrefix (guardEvent m) (m+2) ++
    endsEvent m (startLabel M bits.length).val ++ firstSweep M bits

private theorem filtering_bind {α β : Type} (l : List α) (test : α → Bool) (out : α → β) :
    l.bind (fun x => if test x then [out x] else []) = (l.filter test).map out := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : test x <;> simp [h,List.cons_bind,ih]

theorem firstSweep_eq (M : LogGraph.Machine q a) (bits : List Bool) :
    firstSweep M bits = (emittedGraph M bits.get).map
      (fun p => (.graph,load (vertexCount M bits.length) 0 0 p.1.val p.2.val 0)) := by
  let m := vertexCount M bits.length
  let next (p : Fin m × Fin m) :=
    if checkPair M bits.get p.1 p.2 then [(.graph,load m 0 0 p.1.val p.2.val 0)] else ([] : List Record)
  conv_lhs =>
    rw [firstSweep,replayPrefix,← finRange_values,List.map_bind]
    congr
    · rfl
    · ext i
      rw [secondSweep,replayPrefix,← finRange_values,List.map_bind]
  rw [emittedGraph,← filtering_bind,orderedPairs]
  change ((List.finRange m).bind (fun i => (List.finRange m).bind (fun j => edgeEvent M bits i.val j.val))) =
    (((List.finRange m).bind fun i => (List.finRange m).map fun j => (i,j)).bind next)
  have flat {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
      (l.bind f).bind g = l.bind (fun a => (f a).bind g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.cons_bind,List.append_bind,ih]
  rw [flat]
  congr 1
  funext i
  rw [List.map_bind]
  congr 1
  funext j
  simp [edgeEvent,CheckedEdge,i.isLt,j.isLt,next]

theorem graphReplay_eq (M : LogGraph.Machine q a) (bits : List Bool) :
    graphReplay M bits = signedRecords M bits.get := by
  rw [graphReplay,signedRecords_eq,recordsGraph,firstSweep_eq]
  unfold preamble guardEvent replayPrefix endsEvent startEvent sinkLabel
  rw [List.range_eq_range']
  have h {α β : Type} (l : List α) (f : α → β) : l.bind (fun j => [f j]) = l.map f := by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.cons_bind,List.singleton_append,List.map_cons,ih]
  dsimp only
  rw [h]
  simp [List.append_assoc,nodeEquiv]

end Grid.Closed.Graph
