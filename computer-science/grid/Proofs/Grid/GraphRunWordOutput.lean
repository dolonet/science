import Grid.GraphRunDecode

/-! Address expressions of the signed emitter are evaluated in actual
fixed-width arithmetic. The theorem connecting them to the shared raw
record format applies to every expression in a checked record. -/
namespace Grid.LogGraph.Run
open Complexity.Stream Tape
variable {states alphabet : ℕ}

inductive EvalStack (w : ℕ) : ℕ → Type
  | empty : EvalStack w 0
  | push {n : ℕ} (a : Word w) (s : EvalStack w n) : EvalStack w (n+1)

def EvalStack.head {w n : ℕ} : EvalStack w (n+1) → Word w
  | .push a _ => a

def EvalStack.tail {w n : ℕ} : EvalStack w (n+1) → EvalStack w n
  | .push _ s => s

def EvalStack.payload {w : ℕ} : {n : ℕ} → EvalStack w n → List Bool
  | _, .empty => []
  | _, .push a s => a.digits ++ s.payload

theorem EvalStack.payload_length {w n : ℕ} (s : EvalStack w n) :
    s.payload.length = n*w := by
  induction s with
  | empty => simp [payload]
  | push a s ih => rw [payload,List.length_append,Word.digits_length,ih,Nat.succ_mul,Nat.add_comm]

structure EvalResult (w m value : ℕ) (s : EvalStack w m) where
  stack : EvalStack w (m+1)
  exactValue : ∃ a : Exact w value, stack = .push a.val s

def EvalResult.top {w m value : ℕ} {s : EvalStack w m}
    (r : EvalResult w m value s) : Exact w value :=
  ⟨r.stack.head,by
    obtain ⟨a,h⟩ := r.exactValue
    rw [h]
    exact a.property⟩

def stackRun {w : ℕ} (hw : 0 < w) (f : File) : (e : Expr) →
    e.largest f < 2^w → {m : ℕ} → (s : EvalStack w m) → m+e.peak ≤ 34 →
      EvalResult w m (e.eval f) s
  | .zero, _, _, s, _ => ⟨.push (zero w) s,⟨⟨zero w,rfl⟩,rfl⟩⟩
  | .one, _, _, s, _ => ⟨.push (one hw) s,⟨exactOne hw,rfl⟩⟩
  | .read _, h, _, s, _ =>
    let a := exactWord h
    ⟨.push a.val s,⟨a,rfl⟩⟩
  | .plus p q, h, m, s, hs =>
    let a := stackRun hw f p ((le_max_left ..).trans_lt ((le_max_left ..).trans_lt h)) s (by
      have hp : p.peak ≤ (.plus p q : Expr).peak := le_max_left ..
      omega)
    let b := stackRun hw f q ((le_max_right ..).trans_lt ((le_max_left ..).trans_lt h)) a.stack (by
      have hp : q.peak+1 ≤ (.plus p q : Expr).peak := le_max_right ..
      omega)
    let c := exactAdd a.top b.top ((le_max_right ..).trans_lt h)
    ⟨.push c.val (b.stack.tail.tail),by
      refine ⟨c,?_⟩
      have ha := a.exactValue
      have hb := b.exactValue
      obtain ⟨av,hav⟩ := ha
      obtain ⟨bv,hbv⟩ := hb
      have ht : b.stack.tail.tail = s := by rw [hbv]; change a.stack.tail = s; rw [hav]; rfl
      rw [ht]⟩

theorem stackRun_bound {w m : ℕ} (hw : 0 < w) (f : File) (e : Expr)
    (h : e.largest f < 2^w) (s : EvalStack w m) (hs : m+e.peak ≤ 34) :
    (stackRun hw f e h s hs).stack.payload.length ≤ 34*w := by
  have pos : ∀ a : Expr, 1 ≤ a.peak := by
    intro a
    induction a with
    | zero | one | read => exact le_rfl
    | plus a b ha _ => exact ha.trans (le_max_left ..)
  rw [EvalStack.payload_length]
  have hp := pos e
  exact Nat.mul_le_mul_right _ (by omega)

def evalWord {w : ℕ} (hw : 0 < w) (f : File) (e : Expr)
    (h : e.largest f < 2^w) (hs : e.peak ≤ 34) : Exact w (e.eval f) :=
  (stackRun hw f e h .empty (by simpa only [zero_add] using hs)).top

def putDigits {σ : Type} {w : ℕ} (put : Put σ) (x : Word w) :
    (j : ℕ) → j ≤ w → σ → σ
  | 0, _, s => s
  | j+1, h, s => putDigits put x j (Nat.le_of_lt h) (put s (x.val.testBit j))

theorem putDigits_value {σ : Type} {w : ℕ} (put : Put σ) (x : Word w)
    (j : ℕ) (h : j ≤ w) (s : σ) : putDigits put x j h s = writeDigits put x.val j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih _ _

def putWordLiteral {σ : Type} {w : ℕ} (put : Put σ) (sign : Bool) (x : Word w) (s : σ) :=
  putDigits put x w le_rfl (put (put s true) sign)

theorem putWordLiteral_value {σ : Type} {w : ℕ} (put : Put σ) (sign : Bool)
    (x : Word w) (s : σ) : putWordLiteral put sign x s = putLiteral put w (sign,x.val) s := by
  rw [putWordLiteral,putDigits_value]
  rfl

def putWords {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File) (sign : Bool) :
    (xs : List Expr) → (∀ e ∈ xs, e.peak ≤ 34 ∧ e.largest f < 2^w) → σ → σ
  | [], _, s => s
  | e::xs, h, s =>
    let a := evalWord hw f e (h e (by simp)).2 (h e (by simp)).1
    putWords put hw f sign xs (fun e he => h e (List.mem_cons_of_mem _ he))
      (putWordLiteral put sign a.val s)

theorem putWords_value {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File)
    (sign : Bool) (xs : List Expr) (h : ∀ e ∈ xs, e.peak ≤ 34 ∧ e.largest f < 2^w) (s : σ) :
    putWords put hw f sign xs h s = xs.foldl (putExpr put w f sign) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [putWords,ih,List.foldl_cons,putWordLiteral_value,putExpr,Expr.exec_eval]
    change xs.foldl _ (putLiteral put w (sign,(evalWord hw f e _ _).val.val) s) =
      xs.foldl _ (putLiteral put w (sign,e.eval f) s)
    rw [(evalWord hw f e _ _).property]

def putBlock {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File)
    (b : Block) (h : ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 ∧ e.largest f < 2^w) (s : σ) : σ :=
  let t := putWords put hw f true b.pos (fun e he => h e (List.mem_append.mpr (Or.inl he))) s
  let u := putWords put hw f false b.neg (fun e he => h e (List.mem_append.mpr (Or.inr he))) t
  put u false

theorem putBlock_value {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File)
    (b : Block) (h : ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 ∧ e.largest f < 2^w) (s : σ) :
    putBlock put hw f b h s = putTerm put w f s b := by
  simp only [putBlock,putTerm,putWords_value]

def putBlocks {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File) :
    (bs : List Block) → (∀ b ∈ bs, ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 ∧ e.largest f < 2^w) → σ → σ
  | [], _, s => s
  | b::bs,h,s =>
    putBlocks put hw f bs (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (putBlock put hw f b (h b (by simp)) s)

theorem putBlocks_value {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w) (f : File)
    (bs : List Block) (h : ∀ b ∈ bs, ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 ∧ e.largest f < 2^w) (s : σ) :
    putBlocks put hw f bs h s = bs.foldl (putTerm put w f) s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [putBlocks,ih,putBlock_value,List.foldl_cons]

def writeRecord {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w)
    (r : Record) (h : fitsStack w r) (s : σ) :=
  putBlocks put hw r.2 (code r.1) h s

theorem writeRecord_value {σ : Type} {w : ℕ} (put : Put σ) (hw : 0 < w)
    (r : Record) (h : fitsStack w r) (s : σ) :
    writeRecord put hw r h s = putRecord put w r s := by
  simp only [writeRecord,putRecord,putBlocks_value]

def writeHeader {σ : Type} {w : ℕ} (put : Put σ) (cells : Word w) (s : σ) :=
  putDigits put cells w le_rfl (put (putOnes put w s) false)

theorem writeHeader_value {σ : Type} {w : ℕ} (put : Put σ) (cells : Word w) (s : σ) :
    writeHeader put cells s = putHeader put cells.val w s := by
  simp only [writeHeader,putHeader,putDigits_value]

end Grid.LogGraph.Run
