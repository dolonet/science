import Grid.CircuitRunArithmetic

/-! The signed record emitter evaluates its fixed template on an actual
stack of binary words. It writes one literal or delimiter at a time. -/
namespace Grid.CircuitRun
open Grid.ScanDigits Grid.Complexity.Stream

structure StackResult (w : ℕ) where
  stack : List (Word w)
  occupied : ℕ

abbrev WordFile (w : ℕ) := Reg → Word w
def unpackFile {w : ℕ} (f : WordFile w) : File := fun i => (f i).value

def evalStack {w : ℕ} (f : WordFile w) : Expr → List (Word w) → Option (StackResult w)
  | .zero, s => some ⟨Word.ofNat w 0 :: s, s.length+1⟩
  | .one, s => some ⟨Word.ofNat w 1 :: s, s.length+1⟩
  | .read i, s => some ⟨f i :: s, s.length+1⟩
  | .plus a b, s => do
    let x ← evalStack f a s
    let y ← evalStack f b x.stack
    match y.stack with
    | c :: d :: rest =>
      let v ← d.add c
      some ⟨v :: rest,max x.occupied y.occupied⟩
    | _ => none

theorem eval_largest (f : File) (e : Expr) : e.eval f ≤ e.largest f := by
  cases e <;> simp [Expr.eval, Expr.largest]

theorem evalStack_spec {w : ℕ} (f : WordFile w) (e : Expr) (s : List (Word w))
    (_hw : 1 < 2 ^ w) (h : e.largest (unpackFile f) < 2^w) :
    evalStack f e s =
      some ⟨Word.ofNat w (e.eval (unpackFile f)) :: s,s.length+e.peak⟩ := by
  induction e generalizing s with
  | zero | one => rfl
  | read i => simp [evalStack, Expr.eval, Expr.peak, unpackFile, Word.ofNat_back]
  | plus a b ih₁ ih₂ =>
    let F := unpackFile f
    have H (v : ℕ) (hv : v ≤ (Expr.plus a b).largest F) : v < 2^w := hv.trans_lt h
    have h₁ := H _ (le_trans (le_max_left ..) (le_max_left ..))
    have h₂ := H _ (le_trans (le_max_right ..) (le_max_left ..))
    have hsum : a.eval F + b.eval F < 2^w := H _ (le_max_right ..)
    have ha : a.eval F < 2^w := (eval_largest F a).trans_lt h₁
    have hb : b.eval F < 2^w := (eval_largest F b).trans_lt h₂
    have he : (Word.ofNat w (a.eval F)).value + (Word.ofNat w (b.eval F)).value < 2^w := by
      simpa only [Word.ofNat_value ha, Word.ofNat_value hb] using hsum
    simp only [evalStack, Bind.bind, Option.bind, ih₁ _ h₁, ih₂ _ h₂, Word.add_exact _ _ he,
      Word.ofNat_value ha, Word.ofNat_value hb, Expr.peak, Expr.eval, List.length_cons]
    congr 2
    omega

def emitLiteralWord {σ : Type} {w : ℕ} (put : Put σ) (v : Word w) (sign : Bool) (out : σ) : σ :=
  v.val.reverse.foldl put (put (put out true) sign)

theorem emitLiteralWord_spec {σ : Type} {w : ℕ} (put : Put σ) (v : Word w) (sign : Bool) (out : σ) :
    emitLiteralWord put v sign out = (literalBits w (sign,v.value)).foldl put out := by
  have H := congrArg Subtype.val (Word.ofNat_back v)
  change (encode w v.value).reverse = v.val at H
  unfold emitLiteralWord literalBits
  rw [← H, List.reverse_reverse]
  rfl

def putExprWord {σ : Type} {w : ℕ} (put : Put σ) (f : WordFile w) (pos : Bool) (out : σ)
    (e : Expr) : Option σ := do
  let r ← evalStack f e []
  match r.stack with
  | v :: _ => some (emitLiteralWord put v pos out)
  | [] => none

theorem putExprWord_spec {σ : Type} {w : ℕ} (put : Put σ) (f : WordFile w) (pos : Bool) (out : σ)
    (e : Expr) (hw : 1 < 2^w) (h : e.largest (unpackFile f) < 2^w) :
    putExprWord put f pos out e = some (putExpr put w (unpackFile f) pos out e) := by
  have hv := (eval_largest _ e).trans_lt h
  simp [putExprWord, evalStack_spec _ _ _ hw h, emitLiteralWord_spec, putExpr,
    Expr.exec_eval, putLiteral_spec, Word.ofNat_value hv]

private theorem fold_some {α σ : Type} (f : σ → α → Option σ) (g : σ → α → σ)
    (l : List α) (s : σ) (h : ∀ a ∈ l, ∀ s, f s a = some (g s a)) :
    l.foldl (fun u b => u.bind (fun s => f s b)) (some s) = some (l.foldl g s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, Option.some_bind, h a (by simp)]
    exact ih _ (fun b hb => h b (by simp [hb]))

def putTermWord {σ : Type} {w : ℕ} (put : Put σ) (f : WordFile w) (out : σ)
    (b : Block) : Option σ := do
  let o ← b.pos.foldl (fun u e => u.bind (fun s => putExprWord put f true s e)) (some out)
  let o ← b.neg.foldl (fun u e => u.bind (fun s => putExprWord put f false s e)) (some o)
  some (put o false)

theorem putTermWord_spec {σ : Type} {w : ℕ} (put : Put σ) (f : WordFile w) (out : σ)
    (b : Block) (hw : 1 < 2^w) (h : ∀ e ∈ b.pos ++ b.neg, e.largest (unpackFile f) < 2^w) :
    putTermWord put f out b = some (putTerm put w (unpackFile f) out b) := by
  have hp := fold_some (putExprWord put f true) (putExpr put w (unpackFile f) true) b.pos out
    (fun e he s => putExprWord_spec put f true s e hw (h e (List.mem_append.mpr (Or.inl he))))
  have hn := fold_some (putExprWord put f false) (putExpr put w (unpackFile f) false) b.neg
    (b.pos.foldl (putExpr put w (unpackFile f) true) out)
    (fun e he s => putExprWord_spec put f false s e hw (h e (List.mem_append.mpr (Or.inr he))))
  unfold putTermWord putTerm
  rw [hp]
  change ((b.neg.foldl _ (some _)).bind _) = _
  rw [hn]
  rfl

def putRecordWord {σ : Type} {w : ℕ} (put : Put σ) (tag : Tag) (f : WordFile w) (out : σ) : Option σ :=
  (code tag).foldl (fun u b => u.bind (fun s => putTermWord put f s b)) (some out)

theorem putRecordWord_spec {σ : Type} {w : ℕ} (put : Put σ) (tag : Tag) (f : WordFile w)
    (out : σ) (hw : 1 < 2^w) (h : fitsStack w (tag,unpackFile f)) :
    putRecordWord put tag f out = some (putRecord put w (tag,unpackFile f) out) := by
  apply fold_some
  intro b hb s
  exact putTermWord_spec put f s b hw (fun e he => (h b hb e he).2)

theorem stack_peak_words {w : ℕ} (f : WordFile w) (tag : Tag) (b : Block) (e : Expr)
    (h : fitsStack w (tag,unpackFile f)) (hb : b ∈ code tag) (he : e ∈ b.pos ++ b.neg)
    (hw : 1 < 2^w) :
    ∃ r : StackResult w, evalStack f e [] = some r ∧ r.occupied ≤ 34 ∧
      ∀ a ∈ r.stack, a.val.length = w := by
  obtain ⟨hpeak,hval⟩ := h b hb e he
  refine ⟨_, evalStack_spec f e [] hw hval, ?_, fun a _ => a.property⟩
  simpa using hpeak

end Grid.CircuitRun
