import Grid.SignedTape
import Grid.ScanDigitsSpace

/-! Common binary output for both recognition reductions. The header carries
the number of cells. Each literal is a tag bit, its sign, and a fixed-width
address. A zero tag at a token boundary ends a term. The stream may repeat
a term or literal and may contain a contradictory term. -/
namespace Grid.Complexity.Stream
open Row Grid.ScanDigits

/-- A write-only output action. The receiver's state is not read by the writer. -/
abbrev Put (σ : Type) := σ → Bool → σ

def writeDigits {σ : Type} (put : Put σ) (x : ℕ) : ℕ → σ → σ
  | 0, s => s
  | j + 1, s => writeDigits put x j (put s (x.testBit j))

private theorem encode_succ_front (j x : ℕ) :
    encode (j+1) x = x.testBit j :: encode j x := by
  induction j generalizing x with
  | zero => simp [encode]
  | succ j ih =>
    change encode (j+1) (x/2) ++ [decide (x % 2 = 1)] =
      x.testBit (j+1) :: encode (j+1) x
    rw [ih (x / 2)]
    simp [encode]

theorem writeDigits_spec {σ : Type} (put : Put σ) (x w : ℕ) (s : σ) :
    writeDigits put x w s = (encode w x).foldl put s := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih => rw [writeDigits, ih, encode_succ_front]; rfl

abbrev RawTerm := List (Bool × ℕ)

def rawTerm (f : File) (b : Block) : RawTerm :=
  b.pos.map (fun x => (true, x.eval f)) ++ b.neg.map (fun x => (false, x.eval f))

def rawRecord (r : Record) : List RawTerm :=
  (code r.1).map (rawTerm r.2)

def RawTerm.cube (t : RawTerm) : Cube :=
  ⟨((t.filter Prod.fst).map (idx ∘ Prod.snd)).toFinset,
   ((t.filter (fun a => !a.1)).map (idx ∘ Prod.snd)).toFinset⟩

@[simp] theorem rawTerm_cube (f : File) (b : Block) :
    (rawTerm f b).cube = b.emit f := by
  have h (l : List Expr) (s t : Bool) :
      ((l.map fun x => (t, x.eval f)).filter (fun a => a.1 == s)) =
        if t = s then l.map (fun x => (t, x.eval f)) else [] := by
    induction l with
    | nil => simp
    | cons e l ih => cases s <;> cases t <;> simp_all
  have hp : Prod.fst = (fun a : Bool × ℕ => a.1 == true) := by
    funext a
    cases a.1 <;> rfl
  have hn : (fun a : Bool × ℕ => !a.1) = (fun a : Bool × ℕ => a.1 == false) := by
    funext a
    cases a.1 <;> rfl
  simp [rawTerm, RawTerm.cube, Block.emit, List.filter_append, hp, hn, h, Function.comp_def]

def literalBits (w : ℕ) (a : Bool × ℕ) : List Bool :=
  true :: a.1 :: encode w a.2

def termBits (w : ℕ) (t : RawTerm) : List Bool :=
  (t.bind (literalBits w)) ++ [false]

def recordBits (w : ℕ) (r : Record) : List Bool :=
  (rawRecord r).bind (termBits w)

def rowHeader (cells w : ℕ) : List Bool := unary w ++ encode w cells

def streamBits (cells w : ℕ) (xs : List Record) : List Bool :=
  rowHeader cells w ++ xs.bind (recordBits w)

def putLiteral {σ : Type} (put : Put σ) (w : ℕ) (a : Bool × ℕ) (s : σ) : σ :=
  writeDigits put a.2 w (put (put s true) a.1)

theorem putLiteral_spec {σ : Type} (put : Put σ) (w : ℕ) (a : Bool × ℕ) (s : σ) :
    putLiteral put w a s = (literalBits w a).foldl put s := by
  simp [putLiteral, literalBits, writeDigits_spec]

def putExpr {σ : Type} (put : Put σ) (w : ℕ) (f : File) (sign : Bool) (s : σ) (e : Expr) : σ :=
  putLiteral put w (sign, (e.execute f []).headD 0) s

def putTerm {σ : Type} (put : Put σ) (w : ℕ) (f : File) (s : σ) (b : Block) : σ :=
  put (b.neg.foldl (putExpr put w f false) (b.pos.foldl (putExpr put w f true) s)) false

private theorem foldl_bind {α β σ : Type} (put : σ → β → σ) (f : α → List β)
    (l : List α) (s : σ) :
    (l.bind f).foldl put s = l.foldl (fun u a => (f a).foldl put u) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [List.foldl_append, ih]

theorem putTerm_spec {σ : Type} (put : Put σ) (w : ℕ) (f : File) (s : σ) (b : Block) :
    putTerm put w f s b = (termBits w (rawTerm f b)).foldl put s := by
  unfold putTerm termBits rawTerm
  rw [List.foldl_append]
  have h (b : Bool) : putExpr put w f b =
      fun s a => (literalBits w (b, a.eval f)).foldl put s := by
    funext u e
    simp [putExpr, Expr.exec_eval, putLiteral_spec]
  simp [h, List.append_bind, List.foldl_append, List.map_bind, foldl_bind]

/-- Emits one record. At any point only the record, one expression's scratch
stack, and the current address bit counter are needed. -/
def putRecord {σ : Type} (put : Put σ) (w : ℕ) (r : Record) (s : σ) : σ :=
  (code r.1).foldl (putTerm put w r.2) s

theorem putRecord_spec {σ : Type} (put : Put σ) (w : ℕ) (r : Record) (s : σ) :
    putRecord put w r s = (recordBits w r).foldl put s := by
  have h : putTerm put w r.2 = fun s b => (termBits w (rawTerm r.2 b)).foldl put s := by
    funext u b
    exact putTerm_spec put w r.2 u b
  simp [putRecord, recordBits, rawRecord, List.map_bind, foldl_bind, h]

theorem records_cube (xs : List Record) :
    (xs.bind rawRecord).map RawTerm.cube = tape xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [rawRecord, tape, Function.comp_def] at ih ⊢
    rw [ih]

theorem literal_length (w : ℕ) (a : Bool × ℕ) : (literalBits w a).length = w + 2 := by
  simp [literalBits, Nat.add_assoc]

theorem term_length (w : ℕ) (t : RawTerm) : (termBits w t).length = t.length * (w+2) + 1 := by
  simp [termBits, List.length_bind, Function.comp_def, literal_length, List.map_const,
    List.sum_replicate]

theorem rawRecord_shape (r : Record) : (rawRecord r).length ≤ 2 ∧
    ∀ t ∈ rawRecord r, t.length ≤ 3 := by
  rcases r with ⟨u,f⟩
  have H (b : Block) : (rawTerm f b).length = b.pos.length + b.neg.length := by
    simp [rawTerm]
  cases u with
  | start | guard | graph | ends => simp [rawRecord, code, H]
  | gate b i =>
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> cases b <;> simp [rawRecord, code, H]
  | finish b => cases b <;> simp [rawRecord, code, H]
  | clause p q r => cases p <;> cases q <;> cases r <;> simp [rawRecord, code, H]

theorem record_length (w : ℕ) (r : Record) : (recordBits w r).length ≤ 2 * (3 * (w+2)+1) := by
  obtain ⟨hn, h⟩ := rawRecord_shape r
  have B (l : List RawTerm) (h : ∀ t ∈ l, t.length ≤ 3) :
      (l.bind (termBits w)).length ≤ l.length * (3*(w+2)+1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := Nat.mul_le_mul_right (w+2) (h a (by simp))
      have ht := ih (fun t ht => h t (by simp [ht]))
      rw [List.cons_bind, List.length_append, term_length, List.length_cons, Nat.succ_mul]
      omega
  exact (B _ h).trans (Nat.mul_le_mul_right _ hn)

private theorem eval_le_largest (f : File) (e : Expr) : e.eval f ≤ e.largest f := by
  cases e <;> simp [Expr.eval, Expr.largest]

theorem record_addresses (r : Record) {w : ℕ} (h : fitsStack w r) :
    ∀ t ∈ rawRecord r, ∀ a ∈ t, a.2 < 2 ^ w := by
  intro t ht a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  simp only [rawTerm, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact (eval_le_largest _ _).trans_lt (h b hb e (List.mem_append.mpr (Or.inl he))).2
  · exact (eval_le_largest _ _).trans_lt (h b hb e (List.mem_append.mpr (Or.inr he))).2

end Grid.Complexity.Stream
