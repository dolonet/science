import Grid.WriterRunExpressions

/-! Count terms with the finite tag in the first pass. In the print
pass, run the signed expression while all six record words are live,
then emit its BookTape row. Neither pass reads the output tape. -/
namespace Grid.WriterRun.Record
open Grid.Complexity.Stream Grid.CircuitRun Program

private theorem block_shape (tag : Tag) (b : Block) (hb : b ∈ code tag) :
    b.pos.length+b.neg.length ≤ 3 ∧ ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 := by
  have h := (rawRecord_shape (tag, load 0 0 0 0 0 0)).2
    (rawTerm (load 0 0 0 0 0 0) b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have he (e) (he : e ∈ b.pos ++ b.neg) :=
    (bounded_record (N:=1) le_rfl tag (fun _ => 0) (by simp) hb he).1
  exact ⟨by simpa only [rawTerm,List.length_append,List.length_map] using h,he⟩

def term {w : ℕ} (f : WordFile w) (b : Block) : Program w (Option RawTerm) :=
  bindOption (Expressions.values f b.pos []) (fun p =>
    bindOption (save p (Expressions.values f b.neg [])) (fun q =>
      .done (some (p.map (fun v => (true,v.value)) ++ q.map (fun v => (false,v.value))))))

private theorem term_value {w : ℕ} (f : WordFile w) (b : Block)
    (h : ∀ e ∈ b.pos ++ b.neg, e.largest (unpackFile f) < 2^w) :
    (term f b).value = some (rawTerm (unpackFile f) b) := by
  have hp (e) (he : e ∈ b.pos) := h e (List.mem_append.mpr (Or.inl he))
  have hn (e) (he : e ∈ b.neg) := h e (List.mem_append.mpr (Or.inr he))
  simp only [term,value_bindOption,Expressions.values_value _ _ _ hp,Expressions.values_value _ _ _ hn,
    value_save,List.reverse_nil,List.nil_append,Option.some_bind,value,rawTerm,List.map_map]
  congr 2
  · apply List.map_congr
    intro e he
    simp [Function.comp_def,Word.ofNat_value ((eval_largest _ e).trans_lt (hp e he))]
  · apply List.map_congr
    intro e he
    simp [Function.comp_def,Word.ofNat_value ((eval_largest _ e).trans_lt (hn e he))]

private theorem term_within {w : ℕ} (f : WordFile w) (tag : Tag) (b : Block) (hb : b ∈ code tag) :
    Within (term f b) (40*w+1) := by
  obtain ⟨hl,hh⟩ := block_shape tag b hb
  have hp (e) (he : e ∈ b.pos) := hh e (List.mem_append.mpr (Or.inl he))
  have hn (e) (he : e ∈ b.neg) := hh e (List.mem_append.mpr (Or.inr he))
  apply bindOption_within
  · apply widen (Expressions.values_within f b.pos [] 34 hp)
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    simp only [List.length_nil,zero_add]
    omega
  · intro p h
    have H := Expressions.values_length f b.pos [] p h
    apply bindOption_within
    · apply widen (save_within p (Expressions.values_within f b.neg [] 34 hn))
      rw [H]
      simp only [List.length_nil,zero_add,← Nat.add_assoc,← Nat.add_mul]
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      omega
    · intro _ _
      exact widen (done_within _) (Nat.zero_le _)

private theorem term_length {w : ℕ} (f : WordFile w) (b : Block) (t : RawTerm)
    (h : (term f b).value = some t) : t.length = b.pos.length+b.neg.length := by
  simp only [term, value_bindOption, value_save] at h
  cases hp : (Expressions.values f b.pos []).value with
  | none => rw [hp,Option.none_bind] at h; contradiction
  | some p =>
    rw [hp,Option.some_bind] at h
    cases hn : (Expressions.values f b.neg []).value with
    | none => rw [hn,Option.none_bind] at h; contradiction
    | some q =>
      rw [hn,Option.some_bind] at h
      have he := Option.some.inj h
      rw [← he]
      simp only [List.length_append,List.length_map,Expressions.values_length _ _ _ _ hp,
        Expressions.values_length _ _ _ _ hn,List.length_nil,zero_add]

private theorem row_short (n : ℕ) (t : RawTerm) :
    (RowBridge.row n t).1.length+(RowBridge.row n t).2.length ≤ t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨p,v⟩ := a
    by_cases h : v < n <;> cases p <;>
      simp only [RowBridge.row,RowBridge.side,List.filterMap_cons, Prod.fst,Prod.snd] at ih ⊢ <;>
      simp [h] <;> omega

def blocks {σ : Type} {w : ℕ} (put : Put σ) (n k : ℕ) (f : WordFile w) :
    List Block → σ → Program w (Option σ)
  | [],s => .done (some s)
  | b::t,s => bindOption (term f b) (fun u =>
    (Rows.row put k (RowBridge.row n u) s).thenDo (blocks put n k f t))

theorem blocks_value {σ : Type} {w : ℕ} (put : Put σ) (n k : ℕ) (f : WordFile w)
    (l : List Block) (s : σ) (h : ∀ b ∈ l, ∀ e ∈ b.pos ++ b.neg, e.largest (unpackFile f) < 2^w) :
    (blocks put n k f l s).value =
      some (l.foldl (fun u b => RowBridge.putRow put k u (RowBridge.row n (rawTerm (unpackFile f) b))) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons b t ih =>
    simp only [blocks,value_bindOption,term_value _ _ (h b (by simp)),Option.some_bind,value_then,
      Rows.row_value,List.foldl_cons,ih _ (fun j hj => h j (by simp [hj]))]

theorem blocks_within {σ : Type} {w : ℕ} (put : Put σ) (n k : ℕ) (f : WordFile w)
    (tag : Tag) (l : List Block) (s : σ) (h : ∀ b ∈ l, b ∈ code tag) (hk : k ≤ w) :
    Within (blocks put n k f l s) (40*w+1) := by
  induction l generalizing s with
  | nil => exact widen (done_within _) (Nat.zero_le _)
  | cons b t ih =>
    have hb := h b (by simp)
    apply bindOption_within (term_within f tag b hb)
    intro u hu
    apply then_within
    · have hsize := (term_length f b u hu).trans_le (block_shape tag b hb).1
      exact widen (Rows.row_within put k (RowBridge.row n u) s hk
        ((row_short n u).trans hsize)) (by omega)
    · exact ih _ (fun j hj => h j (by simp [hj]))

def put {σ : Type} {w : ℕ} (emit : Put σ) (n B : ℕ) (s : σ) (r : Record) : Program w (Option σ) :=
  let f : WordFile w := fun i => RegLocal.word w (r.2 i)
  save f.words (blocks emit n (RowBridge.refWidth B) f (code r.1) s)

theorem put_value {σ : Type} {w : ℕ} (emit : Put σ) (n B : ℕ) (s : σ) (r : Record)
    (hf : ∀ i, r.2 i < 2^w) (h : fitsStack w r) :
    (@put σ w emit n B s r).value = some (WriterRun.putRecord emit n B s r) := by
  let f : WordFile w := fun i => RegLocal.word w (r.2 i)
  have he : unpackFile f = r.2 := funext (fun i => RegLocal.word_value (hf i))
  have hfit : ∀ b ∈ code r.1, ∀ e ∈ b.pos ++ b.neg, e.largest (unpackFile f) < 2^w := by
    rw [he]
    exact fun b hb e e' => (h b hb e e').2
  change (blocks emit n (RowBridge.refWidth B) f (code r.1) s).value = _
  rw [blocks_value _ _ _ _ _ _ hfit, he]
  simp only [WriterRun.putRecord,rawRecord,List.foldl_map,RowBridge.putTermBook]

theorem put_within {σ : Type} {w : ℕ} (emit : Put σ) (n B : ℕ) (s : σ) (r : Record)
    (hk : RowBridge.refWidth B ≤ w) : Within (@put σ w emit n B s r) (46*w+1) := by
  apply widen (save_within _ (blocks_within emit n (RowBridge.refWidth B) _ r.1 _ _ (by simp) hk))
  simp [WordFile.words]
  omega

def count {w : ℕ} (seen : Word w) (r : Record) : Program w (Option (Word w)) :=
  ALU.add seen (RegLocal.word w (Expressions.lengthOnly r))

theorem count_value {w : ℕ} (seen : Word w) (r : Record) (h : countRecord seen.value r < 2^w) :
    (count seen r).value = some (Word.ofNat w (countRecord seen.value r)) := by
  have H : Expressions.lengthOnly r < 2^w := by
    rw [Expressions.lengthOnly_value]
    exact (Nat.le_add_left _ _).trans_lt h
  have hp : seen.value + (RegLocal.word w (Expressions.lengthOnly r)).value < 2^w := by
    rw [RegLocal.word_value H,Expressions.lengthOnly_value]
    exact h
  rw [count,ALU.add_value,Word.add_exact _ _ hp,RegLocal.word_value H,Expressions.lengthOnly_value]
  rfl

theorem count_within {w : ℕ} (seen : Word w) (r : Record) :
    Within (count seen r) (2*w+1) := ALU.add_within _ _

end Grid.WriterRun.Record
