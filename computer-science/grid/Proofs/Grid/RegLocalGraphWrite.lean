import Grid.RegLocalGraph

/-! Digit-valued signed output and the graph's packed command dispatch.
The header and literal writers walk fixed-width words by their bits. -/
namespace Grid.RegLocal.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Grid.Complexity.Stream
variable {states alphabet : ℕ}

private theorem fileFits (M : Machine states alphabet) (x : List Bool) (r : Record)
    (hr : r ∈ signedRecords M x.get) : ∀ a, r.2 a < 2 ^ wordBits M x.length := by
  intro a
  exact ((signed_row_reduction M x.get).1.1 r hr a).trans_lt
    (Nat.size_le.mp ((instanceScale_bits M x.get).trans (Nat.le_add_right _ 6)))

def writeRecord {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (r : Record) (s : σ) : σ :=
  (putRecordBits put (wordBits M x.length) s r).getD s

theorem writeRecord_value {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (r : Record) (hr : r ∈ signedRecords M x.get) (s : σ) :
    writeRecord put M x r s = putRecord put (wordBits M x.length) r s := by
  rw [writeRecord,putRecordBits_eq]
  have hw : 1 < 2^wordBits M x.length :=
    (Nat.le_succ 1).trans_lt (by
      have h := Grid.LogGraph.Tape.header_fits M x
      omega)
  rw [Grid.CircuitRun.emitRecord_correct _ _ _ _ (fileFits M x r hr) (exact_stack_bits M x.get r hr) hw]
  rfl

private theorem start_mem (M : Machine states alphabet) (x : List Bool) :
    (.start,load (vertexCount M x.length) 0 0 0 0 0) ∈ signedRecords M x.get := by
  simp [signedRecords,preamble]

private theorem guard_mem (M : Machine states alphabet) (x : List Bool)
    (i : Fin (vertexCount M x.length+2)) :
    (.guard,load (vertexCount M x.length) 0 i.val 0 0 0) ∈ signedRecords M x.get := by
  have hh : i.val ∈ List.range (vertexCount M x.length+2) := List.mem_range.mpr i.isLt
  simp only [signedRecords,preamble,List.mem_append,List.mem_cons,List.mem_map,zero_add,Nat.add_zero]
  exact Or.inl (Or.inr ⟨i.val,hh,rfl⟩)

private theorem end_mem (M : Machine states alphabet) (x : List Bool) :
    (.ends,load (vertexCount M x.length) 0 0 (firstLabel M x.length).val 0 0)
      ∈ signedRecords M x.get := by
  apply List.mem_append.mpr
  right
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem edge_mem (M : Machine states alphabet) (x : List Bool)
    (i j : Fin (vertexCount M x.length)) (h : checkPair M x.get i j = true) :
    (.graph,load (vertexCount M x.length) 0 0 i.val j.val 0) ∈ signedRecords M x.get := by
  apply List.mem_append.mpr
  right
  apply List.mem_cons_of_mem
  apply (List.mem_filterMap _ _).mpr
  refine ⟨(i,j),?_,by simp [nextRecord,h]⟩
  apply List.mem_bind.mpr
  exact ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

def issue {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) : Command M x.length → σ
  | .header => RegLocal.putHeader put (wordBits M x.length) L.cells.val.val s
  | .start => writeRecord put M x (.start,load L.vertices.val.val 0 0 0 0 0) s
  | .guard i => writeRecord put M x (.guard,load L.vertices.val.val 0 i.val 0 0 0) s
  | .ends =>
    let u := firstWord M x.length L
    writeRecord put M x (.ends,load L.vertices.val.val 0 0 u.val.val 0 0) s
  | .edge a b =>
    if check M x L a b then
      writeRecord put M x (.graph,load L.vertices.val.val 0 0 a.val b.val 0) s
    else s

theorem issue_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) (c : Command M x.length) :
    issue put M x L s c = dispatch put M x ⟨L,c⟩ s := by
  cases c with
  | header =>
    change RegLocal.putHeader put (wordBits M x.length) L.cells.val.val s =
      writeHeader put L.cells.val s
    rw [RegLocal.putHeader_value,writeHeader_value]
  | start =>
    simp only [issue,dispatch,writeKnown_value,L.vertices.property]
    exact writeRecord_value put M x _ (start_mem M x) s
  | guard i =>
    simp only [issue,dispatch,writeKnown_value,L.vertices.property]
    exact writeRecord_value put M x _ (guard_mem M x i) s
  | ends =>
    simp only [issue,dispatch,writeKnown_value,L.vertices.property,(firstWord M x.length L).property]
    exact writeRecord_value put M x _ (end_mem M x) s
  | edge i j =>
    simp only [issue,dispatch,RegLocal.Graph.check_value,pair_value]
    unfold putAtPair
    rw [nextBinaryRecord_eq]
    unfold nextRecord
    split
    · rename_i h
      rw [L.vertices.property]
      exact writeRecord_value put M x _ (edge_mem M x i j h) s
    · rfl

def fire {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (R : Resident M x.length) (s : σ) : σ :=
  match decodeCommand M x.length R.packet R.layout with
  | none => s
  | some c => issue put M x R.layout s c

theorem fire_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (R : Resident M x.length) (s : σ) :
    fire put M x R s = Grid.LogGraph.Run.fire put M x R s := by
  simp only [fire,Grid.LogGraph.Run.fire,issue_value]
  rfl

def drive {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) : σ :=
  let step := fun (s : σ) (c : Command M x.length) =>
    fire put M x ⟨L,encodeCommand c⟩ s
  let t := step s .header
  let t := step t .start
  let t := iterate (width_pos M x.length) L.guards (fun u i => step u (.guard i)) t
  let t := step t .ends
  iterate (width_pos M x.length) L.vertices
    (fun t a => iterate (width_pos M x.length) L.vertices
      (fun u b => step u (.edge a b)) t) t

def run {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (s : σ) :=
  drive put M x (prepare M x) s

theorem run_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (s : σ) : run put M x s = Grid.LogGraph.Run.run put M x s := by
  simp only [run,Grid.LogGraph.Run.run,drive,Grid.LogGraph.Run.drive,fire_value]

theorem streams {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (s : σ) : run put M x s = (streamBits (vertexCount M x.length+3) (wordBits M x.length)
      (signedRecords M x.get)).foldl put s := by
  rw [run_value,Grid.LogGraph.Run.run_value]

end Grid.RegLocal.Graph
