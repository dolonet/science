import Grid.WriterRunGraphLocal

/-! Combine the two decoded configurations, the restored input read,
and the chosen instruction's work-cell scan. All retained graph words
are named in the current register frame. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Program
variable {states alphabet : ℕ}

def checkInstruction (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (ins : Instruction states alphabet) : Program (wordBits M n) Bool :=
  if b.1 = ins.state ∧ headStep ins.inputMove a.2.1 b.2.1 ∧ headStep ins.workMove a.2.2.1 b.2.2.1 then
    allWork (cellOK M n L a b ins.write) L.workSizeWord.val.val L.workSizeWord.property.le
  else .done false

theorem checkInstruction_true (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (ins : Instruction states alphabet) :
    (checkInstruction M n L a b ins).value = true ↔ b.1 = ins.state ∧
      headStep ins.inputMove a.2.1 b.2.1 ∧ headStep ins.workMove a.2.2.1 b.2.2.1 ∧
      checkCells (fun i => decide (workDigit M n L b.2.2.2 i =
        if i = a.2.2.1 then ins.write else workDigit M n L a.2.2.2 i)) (workSize M n) le_rfl = true := by
  unfold checkInstruction
  split
  · rename_i h
    simp only [allWork_value,cellOK_value,h.1,h.2.1,h.2.2,true_and]
    have he (f : Fin (workSize M n) → Bool) (k : ℕ) (hk : k ≤ workSize M n)
        (he : k = workSize M n) : checkCells f k hk = checkCells f (workSize M n) le_rfl := by
      subst k
      rfl
    rw [he _ _ _ L.workSizeWord.property]
  · rename_i h
    simp only [value,Bool.false_eq_true,false_iff]
    exact fun h' => h ⟨h'.1,h'.2.1,h'.2.2.1⟩

theorem checkInstruction_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n) (a b : Raw M n)
    (ins : Instruction states alphabet) :
    Within (checkInstruction M n L a b ins) (12*wordBits M n+1) := by
  unfold checkInstruction
  split
  · apply Program.widen (allWork_within _ _ _ (fun i => cellOK_within M n L a b ins.write i))
    omega
  · exact Program.widen (done_within _) (Nat.zero_le _)

-- The transition lookup uses a fixed finite list independent of the input.
private def moves : List Move := [.left,.stay,.right]

private theorem mem_moves (d : Move) : d ∈ moves := by cases d <;> simp [moves]

private def instructions (states alphabet : ℕ) : List (Instruction states alphabet) :=
  (List.finRange states).bind (fun s => (List.finRange alphabet).bind (fun a =>
    moves.bind (fun i => moves.map (fun j => ⟨s,a,i,j⟩))))

private theorem mem_instructions (ins : Instruction states alphabet) : ins ∈ instructions states alphabet := by
  obtain ⟨s,a,i,j⟩ := ins
  exact List.mem_bind.mpr ⟨s,List.mem_finRange _,List.mem_bind.mpr ⟨a,List.mem_finRange _,
    List.mem_bind.mpr ⟨i,mem_moves _,List.mem_map.mpr ⟨j,mem_moves _,rfl⟩⟩⟩⟩

private def dispatchInstructions (M : Machine states alphabet) (s : Fin states) (b : InputSymbol)
    (a : Fin alphabet) := (instructions states alphabet).filter (fun i => decide (i ∈ M.transition s b a))

@[simp] private theorem mem_dispatch (M : Machine states alphabet) (s : Fin states) (b : InputSymbol)
    (a : Fin alphabet) (i : Instruction states alphabet) :
    i ∈ dispatchInstructions M s b a ↔ i ∈ M.transition s b a := by
  rw [dispatchInstructions,List.mem_filter]
  simp [mem_instructions]

def checkRaw (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length) (a b : Raw M x.length) :
    Program (wordBits M x.length) Bool :=
  save (rawWords M x.length a ++ rawWords M x.length b) <|
    (readInput M x L a.2.1).thenDo (fun input =>
      (Program.scope (bank [] [false,false]) (workAt M x.length L a.2.2.2 a.2.2.1)).thenDo (fun r => match r with
        | none => .done false
        | some t => anyInst (checkInstruction M x.length L a b) (dispatchInstructions M a.1 input t)))

theorem checkRaw_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (a b : Raw M x.length) : (checkRaw M x L a b).value = RegLocal.Graph.checkEdge M x L a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkRaw,value_save,value_then,readInput_value,value_scope,workAt_value,anyInst_value,
    List.any_eq_true,mem_dispatch,checkInstruction_true,RegLocal.Graph.checkEdge,RegLocal.Graph.inputAt_value,
    workScan_value,L.workSizeWord.property,decide_eq_true_eq]

theorem checkRaw_within (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (a b : Raw M x.length) : Within (checkRaw M x L a b) (20*wordBits M x.length+3) := by
  apply Program.widen (save_within _ (c:=12*wordBits M x.length+3) ?_)
  · simp only [List.length_append,rawWords_len]
    omega
  apply then_within
  · exact Program.widen (readInput_within M x L a.2.1) (by omega)
  · apply then_within
    · apply Program.widen (scope_within _ (workAt_within M x.length L a.2.2.2 a.2.2.1))
      simp
      omega
    · split
      · exact Program.widen (done_within _) (Nat.zero_le _)
      · exact Program.widen (anyInst_within _ _ (fun ins => checkInstruction_within M x.length L a b ins)) (by omega)

def checkProgram (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : Program (wordBits M x.length) Bool :=
  (save [RegLocal.word _ j.val] (nodeProgram M x.length L i)).thenDo (fun u => match u with
    | none => .done false
    | some a => (save (rawWords M x.length a) (nodeProgram M x.length L j)).thenDo (fun v => match v with
      | none => .done (decide (a.1 ∈ M.accepting))
      | some b => checkRaw M x L a b))

theorem checkProgram_value (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) :
    (checkProgram M x L i j).value = RegLocal.Graph.check M x L i j := by
  simp only [checkProgram,value_then,value_save,nodeProgram_value,RegLocal.Graph.check]
  cases node M x.length L i with
  | none => rfl
  | some a =>
    simp only [value_then,value_save,nodeProgram_value]
    cases node M x.length L j with
    | none => rfl
    | some b => exact checkRaw_value M x L a b

theorem checkProgram_within (M : Machine states alphabet) (x : List Bool) (L : Layout M x.length)
    (i j : Fin (vertexCount M x.length)) : Within (checkProgram M x L i j) (20*wordBits M x.length+3) := by
  apply then_within
  · apply Program.widen (save_within [_] (nodeProgram_within M x.length L i))
    simp
    omega
  · split
    · exact Program.widen (done_within _) (Nat.zero_le _)
    · rename_i a _
      apply then_within
      · apply Program.widen (save_within _ (nodeProgram_within M x.length L j))
        simp
        omega
      · split
        · exact Program.widen (done_within _) (Nat.zero_le _)
        · exact checkRaw_within M x L a _

end Grid.WriterRun.Graph
