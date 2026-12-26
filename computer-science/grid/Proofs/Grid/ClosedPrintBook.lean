import Grid.ClosedPrintRows

/-! Relate the emitted sign fields to the BookTape rows of each
fixed signed record. No reference is lost when all addresses fit. -/
namespace Grid.Closed.Graph
open Register Complexity.Stream CircuitTape ScanDigits

private theorem side_addresses (n : ℕ) (f : Grid.Complexity.Stream.File) (s t : Bool)
    (xs : List Complexity.Stream.Expr) (h : ∀ e ∈ xs, e.eval f < n) :
    (RowBridge.side n s (xs.map (fun e => (t,e.eval f)))).map Fin.val =
      if s = t then xs.map (fun e => e.eval f) else [] := by
  induction xs with
  | nil => by_cases q : s = t <;> simp [q,RowBridge.side]
  | cons e xs ih =>
    have hE := h e (List.mem_cons_self ..)
    have hT := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    by_cases q : s = t
    · subst t
      simp only [if_pos rfl] at hT ⊢
      simpa [RowBridge.side,hE] using congrArg (List.cons (e.eval f)) hT
    · have hq : t ≠ s := Ne.symm q
      simpa [RowBridge.side,q,hq] using hT

theorem block_fields_eq (n k : ℕ) (f : Grid.Complexity.Stream.File) (b : Block)
    (h : ∀ e ∈ b.pos ++ b.neg, e.eval f < n) :
    blockFields k f b = BookTape.rowBits k (RowBridge.row n (rawTerm f b)) := by
  have hp := side_addresses n f true true b.pos (fun e he => h e (List.mem_append.mpr (Or.inl he)))
  have hn := side_addresses n f false false b.neg (fun e he => h e (List.mem_append.mpr (Or.inr he)))
  have ha := side_addresses n f true false b.neg (fun e he => h e (List.mem_append.mpr (Or.inr he)))
  have hb := side_addresses n f false true b.pos (fun e he => h e (List.mem_append.mpr (Or.inl he)))
  have hsplit (s : Bool) : RowBridge.side n s (rawTerm f b) =
      RowBridge.side n s (b.pos.map (fun e => (true,e.eval f))) ++
      RowBridge.side n s (b.neg.map (fun e => (false,e.eval f))) := by
    simp [RowBridge.side,rawTerm,List.filterMap_append]
  have hP : ((RowBridge.row n (rawTerm f b)).1).map Fin.val = b.pos.map (fun e => e.eval f) := by
    simp only [RowBridge.row,hsplit,List.map_append,hp,ha]
    simp
  have hN : ((RowBridge.row n (rawTerm f b)).2).map Fin.val = b.neg.map (fun e => e.eval f) := by
    simp only [RowBridge.row,hsplit,List.map_append,hb,hn]
    simp
  have hLP : (RowBridge.row n (rawTerm f b)).1.length = b.pos.length := by simpa using congrArg List.length hP
  have hLN : (RowBridge.row n (rawTerm f b)).2.length = b.neg.length := by simpa using congrArg List.length hN
  have hh (part : List (Fin n)) (xs : List Complexity.Stream.Expr)
      (he : part.map Fin.val = xs.map (fun e => e.eval f)) :
      (part.map (fun i => encode k i.val)).join = xs.bind (fun e => encode k (e.eval f)) := by
    calc
      _ = ((part.map Fin.val).map (encode k)).join := by simp only [List.map_map,Function.comp_def]
      _ = _ := by rw [he,List.map_map]; rfl
  simp only [blockFields,signedFields,BookTape.rowBits,BookTape.sideBits,hLP,hLN,BookTape.references,
    hh _ _ hP,hh _ _ hN,List.cons_append]

theorem records_fields_eq (n k : ℕ) (f : Grid.Complexity.Stream.File) (l : List Block)
    (h : ∀ b ∈ l, ∀ e ∈ b.pos ++ b.neg, e.eval f < n) :
    l.bind (blockFields k f) = BookTape.rowTape k ((l.map (rawTerm f)).map (RowBridge.row n)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.cons_bind,List.map_cons,List.map_cons,BookTape.rowTape_cons,
      block_fields_eq n k f b (h b (List.mem_cons_self ..)),ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem largest_eval (f : Grid.Complexity.Stream.File) (e : Complexity.Stream.Expr) : e.largest f = e.eval f := by
  induction e with
  | plus x y xh yh =>
    simp only [Expr.largest,Expr.eval,xh,yh]
    exact max_eq_right (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  | _ => rfl

private theorem all_heights (t : Tag) :
    (code t).all (fun b => (b.pos++b.neg).all (fun e => decide (expressionHeight e ≤ 24))) = true := by
  cases t with
  | gate b i =>
    have H : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases H with rfl|rfl|rfl|rfl <;> cases b <;> decide
  | finish b => cases b <;> decide
  | clause p q r => cases p <;> cases q <;> cases r <;> decide
  | _ => decide

theorem shape_safe (t : Tag) (f : Grid.Complexity.Stream.File) (n w : ℕ)
    (hn : n ≤ 2^w) (h4 : 4 ≤ 2^w)
    (h : ∀ b ∈ code t, ∀ e ∈ b.pos ++ b.neg, e.eval f < n) :
    ∀ b ∈ code t, b.pos.length < 2^w ∧ b.neg.length < 2^w ∧
      ∀ e ∈ b.pos ++ b.neg, SafeExpr w f e := by
  intro b hb
  have hL := (rawRecord_shape (t,f)).2 (rawTerm f b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  simp only [rawTerm,List.length_append,List.length_map] at hL
  have hH := (List.all_eq_true.mp (all_heights t)) b hb
  exact ⟨by omega,by omega,fun e he => ⟨of_decide_eq_true ((List.all_eq_true.mp hH) e he),
    (largest_eval f e).symm ▸ (h b hb e he).trans_le hn⟩⟩

end Grid.Closed.Graph
