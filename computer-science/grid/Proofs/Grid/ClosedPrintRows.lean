import Grid.ClosedPrintExpression

/-! Emit the two tagged sign lists as ordinary BookTape bits, in the
original expression-list order and with the marked reference width. -/
namespace Grid.Closed.Graph
open Register Code Macro Complexity.Stream CircuitTape ScanDigits

def IsPrintData (f : DataSlots) : Prop := ∀ r, (f r).val < 54

def KeptByPrint (u v : Values 96) : Prop := ∀ j, PrintKeep 0 j → j ≠ 54 → u j = v j

private theorem kept_comp {u v z : Values 96} (h : KeptByPrint u v) (g : KeptByPrint v z) : KeptByPrint u z :=
  fun i a b => (h i a b).trans (g i a b)

private theorem data_kept {f : DataSlots} {u v : Values 96} (hf : IsPrintData f) (h : KeptByPrint u v) :
    u ∘ f = v ∘ f := by
  funext r
  have H := hf r
  exact h (f r) (Or.inl (by omega)) (fun e => by rw [e] at H; contradiction)

def SafeExpr (w : ℕ) (f : Grid.Complexity.Stream.File) (e : Complexity.Stream.Expr) : Prop :=
  expressionHeight e ≤ 24 ∧ e.largest f < 2^w

def signedFields (k : ℕ) (f : Grid.Complexity.Stream.File) (tag : Bool) (x : List Complexity.Stream.Expr) : List Bool :=
  tag :: encode k x.length ++ x.bind (fun e => encode k (e.eval f))

def blockFields (k : ℕ) (f : Grid.Complexity.Stream.File) (b : Block) : List Bool :=
  true :: signedFields k f false b.pos ++ signedFields k f true b.neg

private theorem print_values (input : Grid.Closed.Tape) (w k : ℕ) (hk : k ≤ w)
    (f : DataSlots) (hf : IsPrintData f) (l : List Complexity.Stream.Expr) (v : Values 96) (hv : Fits v w)
    (hm : v 56 = 2^k-1) (h : ∀ e ∈ l, SafeExpr w (v ∘ f) e) :
    ∃ z, Fits z w ∧ KeptByPrint z v ∧
      Changes (commands (l.map (fun e => Print.expression printer f e 0 54 ≫ₛ prefixBy 54 56))) input w v
        (l.bind (fun e => encode k (e.eval (v ∘ f)))) z := by
  induction l generalizing v with
  | nil => exact ⟨v,hv,fun _ _ _ => rfl,.skip _⟩
  | cons e l ih =>
    obtain ⟨hHeight,hL⟩ := h e (List.mem_cons_self ..)
    obtain ⟨u,hu,huE,huK,huA⟩ := expression_changes input w f hf e 0 54 (by simpa only [zero_add] using hHeight)
      (by decide) (by decide) v hv hL
    have huM : u 56 = 2^k-1 := (huK 56 (Or.inl (by decide)) (by decide)).trans hm
    have he := prefixBy_changes input w k u hu (i:=54) (j:=56) (by decide) hk huM
    have hData := data_kept hf huK
    obtain ⟨z,hz,hzK,hzE⟩ :=
      ih u hu huM (by rw [hData]; exact fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨z,hz,kept_comp hzK huK,?_⟩
    rw [hData] at hzE
    rw [huE] at he
    exact (huA.seq he).seq hzE

theorem side_changes (input : Grid.Closed.Tape) (w k : ℕ) (hk : k ≤ w)
    (f : DataSlots) (hf : IsPrintData f) (tag : Bool) (l : List Complexity.Stream.Expr)
    (v : Values 96) (hv : Fits v w) (hm : v 56 = 2^k-1)
    (hl : l.length < 2^w) (h : ∀ e ∈ l, SafeExpr w (v ∘ f) e) :
    ∃ z, Fits z w ∧ KeptByPrint z v ∧
      Changes (Print.side printer f tag l) input w v (signedFields k (v ∘ f) tag l) z := by
  let a := Function.update v 54 l.length
  have ha := updates_fit hv 54 _ hl
  have haM : a 56 = 2^k-1 := by simpa [a] using hm
  have haK : KeptByPrint a v := fun j _ hj => by simp [a,hj]
  have hData := data_kept hf haK
  obtain ⟨z,hz,hzK,hzE⟩ := print_values input w k hk f hf l a ha haM (by rwa [hData])
  have haE := install_changes input w v 54 l.length hl
  have hnE := prefixBy_changes input w k a ha (i:=54) (j:=56) (by decide) hk haM
  have ht : Eval (Macro.emit tag) (bank input w v) [tag] (bank input w v) := Eval.atom (.emit tag) _
  refine ⟨z,hz,kept_comp hzK haK,?_⟩
  rw [hData] at hzE
  simpa only [a,Function.update_same,signedFields,List.nil_append,List.singleton_append] using
    ht.seq (haE.seq (hnE.seq hzE))

theorem row_changes (input : Grid.Closed.Tape) (w k : ℕ) (hk : k ≤ w)
    (f : DataSlots) (hf : IsPrintData f) (b : Block)
    (v : Values 96) (hv : Fits v w) (hm : v 56 = 2^k-1)
    (hp : b.pos.length < 2^w) (hn : b.neg.length < 2^w)
    (h : ∀ e ∈ b.pos ++ b.neg, SafeExpr w (v ∘ f) e) :
    ∃ z, Fits z w ∧ KeptByPrint z v ∧
      Changes (Print.row printer f b) input w v (blockFields k (v ∘ f) b) z := by
  obtain ⟨u,hu,huK,huE⟩ := side_changes input w k hk f hf false b.pos v hv hm hp
    (fun e he => h e (List.mem_append.mpr (Or.inl he)))
  have huM : u 56 = 2^k-1 := (huK 56 (Or.inl (by decide)) (by decide)).trans hm
  have hData := data_kept hf huK
  obtain ⟨z,hz,hzK,hzE⟩ := side_changes input w k hk f hf true b.neg u hu huM hn
    (fun e he => hData.symm ▸ h e (List.mem_append.mpr (Or.inr he)))
  rw [hData] at hzE
  refine ⟨z,hz,kept_comp hzK huK,?_⟩
  exact (Eval.atom (.emit true) (bank input w v)).seq (huE.seq hzE)

theorem record_changes (input : Grid.Closed.Tape) (w k : ℕ) (hk : k ≤ w)
    (f : DataSlots) (hf : IsPrintData f) (l : List Block)
    (v : Values 96) (hv : Fits v w) (hm : v 56 = 2^k-1)
    (h : ∀ b ∈ l, b.pos.length < 2^w ∧ b.neg.length < 2^w ∧
      ∀ e ∈ b.pos ++ b.neg, SafeExpr w (v ∘ f) e) :
    ∃ z, Fits z w ∧ KeptByPrint z v ∧
      Changes (commands (l.map (Print.row printer f))) input w v (l.bind (blockFields k (v ∘ f))) z := by
  induction l generalizing v with
  | nil => exact ⟨v,hv,fun _ _ _ => rfl,.skip _⟩
  | cons b l ih =>
    have H := h b (List.mem_cons_self ..)
    obtain ⟨u,hu,huK,huE⟩ := row_changes input w k hk f hf b v hv hm H.1 H.2.1 H.2.2
    have huM : u 56 = 2^k-1 := (huK 56 (Or.inl (by decide)) (by decide)).trans hm
    have hData := data_kept hf huK
    obtain ⟨z,hz,hzK,hzE⟩ := ih u hu huM (by rw [hData]; exact fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [hData] at hzE
    exact ⟨z,hz,kept_comp hzK huK,huE.seq hzE⟩

end Grid.Closed.Graph
