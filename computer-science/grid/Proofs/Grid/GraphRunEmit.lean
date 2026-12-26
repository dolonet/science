import Grid.GraphRunLocal
import Grid.GraphRunInitial
import Grid.GraphRunWordOutput

/-! Composition of the bounded edge checker, loop counters and signed
bit writer. The type of each callback keeps its current vertex in range. -/
namespace Grid.LogGraph.Run
open Tape Complexity.Stream
variable {states alphabet : ℕ}

def iterateFrom {σ : Type} {w n : ℕ} (hw : 0 < w) (hn : n < 2^w)
    (f : σ → Fin n → σ) : (i : Word w) → (j : ℕ) → i.val+j ≤ n → σ → σ
  | _,0,_,s => s
  | i,j+1,h,s =>
    let k := add i (one hw) (by change i.val+1 < 2^w; omega)
    iterateFrom hw hn f k j (by
      change (add i (one hw) _).val+j ≤ n
      rw [add_value]
      change i.val+1+j ≤ n
      omega) (f s ⟨i.val,by omega⟩)

theorem iterateFrom_value {σ : Type} {w n : ℕ} (hw : 0 < w) (hn : n < 2^w)
    (f : σ → Fin n → σ) (i : Word w) (j : ℕ) (h : i.val+j ≤ n) (s : σ) :
    iterateFrom hw hn f i j h s = scanFrom f i.val j h s := by
  induction j generalizing i s with
  | zero => rfl
  | succ j ih =>
    rw [iterateFrom,scanFrom,ih]
    simp only [add_value,one]

def iterate {σ : Type} {w n : ℕ} (hw : 0 < w) (N : Exact w n)
    (f : σ → Fin n → σ) (s : σ) : σ :=
  iterateFrom hw (N.property ▸ N.val.isLt) f (zero w) N.val.val
    (by rw [zero,zero_add,N.property]) s

theorem iterate_value {σ : Type} {w n : ℕ} (hw : 0 < w) (N : Exact w n)
    (f : σ → Fin n → σ) (s : σ) : iterate hw N f s = foreach f s := by
  unfold iterate foreach
  rw [iterateFrom_value]
  change scanFrom f 0 N.val.val _ s = _
  obtain ⟨⟨j,hj⟩,h⟩ := N
  change j = n at h
  subst j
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

private def writeKnown {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (r : Record) (h : r ∈ signedRecords M x.get) (s : σ) : σ :=
  writeRecord put (width_pos M x.length) r (exact_stack_bits M x.get r h) s

theorem writeKnown_value {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (r : Record) (h : r ∈ signedRecords M x.get) (s : σ) :
    writeKnown put M x r h s = putRecord put (wordBits M x.length) r s :=
  writeRecord_value ..


def pair {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (i j : Fin (vertexCount M x.length)) (s : σ) : σ :=
  if h : check M x L i j = true then
    writeKnown put M x (.graph,load L.vertices.val.val 0 0 i.val j.val 0)
      (by rw [L.vertices.property]; exact edge_mem M x i j ((check_value M x L i j) ▸ h)) s
  else s

theorem pair_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (i j : Fin (vertexCount M x.length)) (s : σ) :
    pair put M x L i j s = putAtPair put M x i j s := by
  simp only [pair,check_value,writeKnown_value,L.vertices.property,putAtPair,nextBinaryRecord_eq,nextRecord]
  split <;> rfl

/-- The state handed to the bit interpreter contains the fixed layout
and one active command. Graph labels are bounded by the current layout. -/
inductive Command (M : Machine states alphabet) (n : ℕ)
  | header
  | start
  | guard (i : Fin (vertexCount M n+2))
  | ends
  | edge (i j : Fin (vertexCount M n))

structure Frame (M : Machine states alphabet) (n : ℕ) where
  registers : Layout M n
  command : Command M n

def dispatch {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (F : Frame M x.length) (s : σ) : σ :=
  let L := F.registers
  match F.command with
  | .header => writeHeader put L.cells.val s
  | .start => writeKnown put M x (.start,load L.vertices.val.val 0 0 0 0 0)
      (by dsimp only [L]; rw [F.registers.vertices.property]; exact start_mem M x) s
  | .guard i => writeKnown put M x (.guard,load L.vertices.val.val 0 i.val 0 0 0)
      (by dsimp only [L]; rw [F.registers.vertices.property]; exact guard_mem M x i) s
  | .ends =>
    let u := firstWord M x.length L
    writeKnown put M x (.ends,load L.vertices.val.val 0 0 u.val.val 0 0)
      (by rw [L.vertices.property,u.property]; exact end_mem M x) s
  | .edge a b => pair put M x L a b s

def emitWith {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) : σ :=
  let t := dispatch put M x ⟨L,.header⟩ s
  let t := dispatch put M x ⟨L,.start⟩ t
  let t := iterate (width_pos M x.length) L.guards
    (fun u i => dispatch put M x ⟨L,.guard i⟩ u) t
  let t := dispatch put M x ⟨L,.ends⟩ t
  iterate (width_pos M x.length) L.vertices
    (fun t a => iterate (width_pos M x.length) L.vertices
      (fun u b => dispatch put M x ⟨L,.edge a b⟩ u) t) t

theorem emitWith_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) :
    emitWith put M x L s = Tape.emit put M x s := by
  simp only [emitWith,dispatch,writeHeader_value,writeKnown_value,iterate_value,pair_value,
    L.cells.property,L.vertices.property,(firstWord M x.length L).property,Tape.emit,putPreamble]
  rfl

def emit {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (s : σ) :=
  emitWith put M x (layout M x.length) s

theorem emit_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool) (s : σ) :
    emit put M x s = Tape.emit put M x s := emitWith_value ..

def bitList (M : Machine states alphabet) (x : List Bool) : List Bool :=
  (emit (fun l bit => bit :: l) M x []).reverse

theorem bitList_value (M : Machine states alphabet) (x : List Bool) :
    bitList M x = Tape.bitList M x := by simp only [bitList,emit_value,Tape.bitList]

theorem reduction (M : Machine states alphabet) (x : List Bool) :
    decodeStream (bitList M x) = some (vertexCount M x.length+3,tape (signedRecords M x.get)) ∧
    realizes (vertexCount M x.length+3) 1 1 2
      (instanceScale M x.get) (signedRecords M x.get) (Accepts M x.get) := by
  rw [bitList_value]
  exact binary_reduction M x

end Grid.LogGraph.Run
