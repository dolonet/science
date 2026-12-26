import Grid.FixedSignedRows
import Grid.RowAddress

/-! The numeric rows preserve every emitted term and every repeated
literal in its original sign-list order. -/
namespace Grid.FixedSigned
open Complexity.Stream Complexity.CookTableau MatchCost

def numericRecords (m : ℕ) (cs : List RawClause) : List Record :=
  preamble m cs.length ++
    (List.range cs.length).map (fun i => Pipeline.Binary.rawSignedClause m cs.length (atClause cs i) i)

def erasedClauses (C : ClauseStream) : List RawClause := C.clauses.map Pipeline.eraseClause

theorem terms_records (m : ℕ) (cs : List RawClause) :
    terms m cs = (numericRecords m cs).bind (fun r => (code r.1).map (blockRow r.2)) := by
  simp only [terms,numericRecords,preamble,init,guard,clause,blockRows,file,Pipeline.Binary.rawSignedClause,
    List.append_bind,List.cons_bind,List.map_bind,Function.comp_def,List.append_assoc]
  rfl

theorem records_exact (C : ClauseStream) :
    numericRecords C.variableCount (erasedClauses C) = recordsFormula C.formula := by
  unfold numericRecords recordsFormula
  rw [show (erasedClauses C).length = C.clauses.length by simp [erasedClauses]]
  rw [← List.map_coe_finRange C.clauses.length,List.map_map]
  apply congrArg ((preamble C.variableCount C.clauses.length) ++ ·)
  apply congrArg (List.map · (List.finRange C.clauses.length))
  funext j
  have H : (erasedClauses C).get? j.val = some (Pipeline.eraseClause (C.formula j)) := by
    simp [erasedClauses,List.get?_map,List.get?_eq_get j.isLt,ClauseStream.formula]
  change Pipeline.Binary.rawSignedClause C.variableCount C.clauses.length
    ((erasedClauses C).get? j.val |>.getD ((0,false),(0,false),(0,false))) j.val = clauseRecord j (C.formula j)
  rw [H]
  rfl

def eraseRow {n : ℕ} (a : BookTape.RawRow n) : Row :=
  (a.1.map Fin.val,a.2.map Fin.val)

theorem side_numeric (n : ℕ) (b : Bool) (t : RawTerm) (H : ∀ a ∈ t, a.2 < n) :
    (RowBridge.side n b t).map Fin.val = (t.filter (fun a => a.1 == b)).map Prod.snd := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have h := H a (List.mem_cons_self ..)
    have ht := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
    by_cases h₁ : a.1 = b
    · have h₂ : (a.1 == b) = true := by simpa only [beq_iff_eq] using h₁
      have hp : a.1 = b ∧ a.2 < n := ⟨h₁,h⟩
      simp only [RowBridge.side,List.filterMap_cons,dif_pos hp,List.filter_cons,h₂,if_true,List.map_cons]
      exact congrArg (a.2 :: ·) ht
    · have h₂ : (a.1 == b) = false := Bool.eq_false_of_not_eq_true (by simpa only [beq_iff_eq] using h₁)
      have hd : ¬ (a.1 = b ∧ a.2 < n) := fun h => h₁ h.1
      simp only [RowBridge.side,List.filterMap_cons,dif_neg hd,List.filter_cons,h₂,Bool.false_eq_true,if_false]
      exact ht

private theorem filter_sign (u : File) (b t : Bool) (l : List Expr) :
    ((l.map fun e => (b,e.eval u)).filter fun p => p.1 == t).map Prod.snd =
      if b = t then l.map (fun e => e.eval u) else [] := by
  cases b <;> cases t <;> induction l <;> simp_all

theorem erase_block (n : ℕ) (u : File) (b : Block) (H : ∀ a ∈ rawTerm u b, a.2 < n) :
    eraseRow (RowBridge.row n (rawTerm u b)) = blockRow u b := by
  rw [eraseRow,RowBridge.row,side_numeric _ _ _ H,side_numeric _ _ _ H]
  simp only [rawTerm,List.filter_append,List.map_append,filter_sign,
    Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,List.nil_append,List.append_nil,blockRow]

theorem terms_exact (C : ClauseStream) :
    let n := C.variableCount+C.clauses.length+3
    terms C.variableCount (erasedClauses C) = (RowBridge.rows n (recordsFormula C.formula)).map eraseRow := by
  dsimp only
  rw [terms_records,records_exact,RowBridge.rows,List.map_map,List.bind_map]
  apply List.bind_congr
  intro r hr
  simp only [rawRecord,List.map_map,Function.comp_def]
  apply List.map_congr
  intro b hb
  symm
  apply erase_block
  intro v hv
  apply RowTransfer.formula_refs C.formula (rawTerm r.2 b) _ v hv
  exact List.mem_bind.mpr ⟨r,hr,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

end Grid.FixedSigned
