import Grid.RSpaceBudget

/-! A continuation machine for a fixed scalar expression. The two
read-only sources are outside the work configuration. Saved operand
values and loop registers are explicit. Environments are finite lists. -/
namespace Grid.Register.RSpace

structure Input where
  bits : Bits
  vector : Bits

abbrev Bank := List ℕ

def Input.store (I : Input) (b : Bank) : Store := ⟨I.bits,fun j => (b.get? j).getD 0,I.vector⟩

@[simp] theorem Input.push (I : Input) (b : Bank) (v : ℕ) :
    I.store (v::b) = (I.store b).push v := by
  unfold Input.store Store.push
  congr 1
  funext j
  cases j <;> rfl

inductive Unary
  | input | peek | digits

def Unary.value (u : Unary) (I : Input) (a : ℕ) : ℕ :=
  match u with
  | .input => (bit I.bits a).toNat
  | .peek => (bit I.vector a).toNat
  | .digits => CircuitRun.binarySize a

inductive Frame
  | unary (u : Unary)
  | left (o : Op) (right : Expr) (bank : Bank)
  | right (o : Op) (first : ℕ)
  | branch (yes no : Expr) (bank : Bank)
  | count (cap start body : Expr) (bank : Bank)
  | cap (count : ℕ) (start body : Expr) (bank : Bank)
  | start (count cap : ℕ) (body : Expr) (bank : Bank)
  | iteration (index remaining cap : ℕ) (body : Expr) (bank : Bank)

inductive Focus
  | evaluate (p : Expr) (bank : Bank)
  | return (value : ℕ)

structure Configuration where
  focus : Focus
  stack : List Frame

abbrev enter (p : Expr) (b : Bank) (k : List Frame) : Configuration := ⟨.evaluate p b,k⟩
abbrev ret (v : ℕ) (k : List Frame) : Configuration := ⟨.return v,k⟩

def nextIteration (p : Expr) (b : Bank) (cap index remaining acc : ℕ) (k : List Frame) : Configuration :=
  match remaining with
  | 0 => ret acc k
  | n+1 => enter p (acc::index::b) (.iteration index n cap p b::k)

def transition (I : Input) : Configuration → Option Configuration
  | ⟨.evaluate p b,k⟩ => some <| match p with
    | .lit v => ret v k
    | .slot j => ret ((b.get? j).getD 0) k
    | .length => ret I.bits.length k
    | .input c => enter c b (.unary .input::k)
    | .peek c => enter c b (.unary .peek::k)
    | .digits c => enter c b (.unary .digits::k)
    | .op o l r => enter l b (.left o r b::k)
    | .branch c p q => enter c b (.branch p q b::k)
    | .loop n cap initial body => enter n b (.count cap initial body b::k)
  | ⟨.return _,[]⟩ => none
  | ⟨.return v,f::k⟩ => some <| match f with
    | .unary u => ret (u.value I v) k
    | .left o r b => enter r b (.right o v::k)
    | .right o a => ret (o.run a v) k
    | .branch p q b => enter (if v = 1 then p else q) b k
    | .count cap a p b => enter cap b (.cap v a p b::k)
    | .cap n a p b => enter a b (.start n v p b::k)
    | .start n cap p b => nextIteration p b cap 0 n v k
    | .iteration j n cap p b => nextIteration p b cap (j+1) n (min cap v) k

def scalars : Frame → List ℕ
  | .unary _ => []
  | .left _ _ b | .branch _ _ b | .count _ _ _ b => b
  | .right _ a => [a]
  | .cap n _ _ b => n::b
  | .start n cap _ b => n::cap::b
  | .iteration j n cap _ b => j::n::cap::b

def live (s : Configuration) : List ℕ :=
  let data := match s.focus with | .evaluate _ b => b | .return v => [v]
  data ++ (s.stack.map scalars).join

def Within (m words : ℕ) (s : Configuration) : Prop :=
  (live s).length ≤ words ∧ ∀ x ∈ live s, x ≤ m

inductive Trace (I : Input) (m words : ℕ) : ℕ → Configuration → Configuration → Prop
  | here {s} : Within m words s → Trace I m words 0 s s
  | step {n s t u} : Within m words s → transition I s = some t →
      Trace I m words n t u → Trace I m words (n+1) s u

theorem Trace.first {I : Input} {m w n : ℕ} {s t : Configuration} (h : Trace I m w n s t) :
    Within m w s := by cases h <;> assumption

theorem Trace.last {I : Input} {m w n : ℕ} {s t : Configuration} (h : Trace I m w n s t) :
    Within m w t := by induction h with | here h => exact h | step _ _ _ ih => exact ih

theorem Trace.thenTrace {I : Input} {m w n k : ℕ} {s t u : Configuration}
    (h : Trace I m w n s t) (g : Trace I m w k t u) : Trace I m w (n+k) s u := by
  induction h with
  | here => simpa only [zero_add] using g
  | step H he _ ih => rw [Nat.succ_add]; exact .step H he (ih g)

theorem Trace.raise {I : Input} {m w m' w' n : ℕ} {s t : Configuration}
    (h : Trace I m w n s t) (hm : m ≤ m') (hw : w ≤ w') : Trace I m' w' n s t := by
  have W (u : Configuration) (hu : Within m w u) : Within m' w' u :=
    ⟨hu.1.trans hw,fun x hx => (hu.2 x hx).trans hm⟩
  induction h with
  | here H => exact .here (W _ H)
  | step H he _ ih => exact .step (W _ H) he ih

def run (I : Input) : ℕ → Configuration → Option ℕ
  | 0,⟨.return v,[]⟩ => some v
  | 0,_ => none
  | n+1,s => match transition I s with
    | some t => run I n t
    | none => match s with | ⟨.return v,[]⟩ => some v | _ => none

theorem Trace.exec {I : Input} {m w n : ℕ} {s t : Configuration} {v : ℕ}
    (h : Trace I m w n s t) (ht : t = ret v []) (fuel : ℕ) (hf : n ≤ fuel) : run I fuel s = some v := by
  induction h generalizing fuel with
  | here => rw [ht]; cases fuel <;> rfl
  | step _ h _ ih =>
    cases fuel with
    | zero => omega
    | succ k => simp only [run,h]; exact ih ht _ (by omega)

end Grid.Register.RSpace
