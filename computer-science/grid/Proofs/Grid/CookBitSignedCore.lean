import Grid.CookBitCompileCost
import Grid.CircuitTapeDecode

/-! The signed row writer evaluates register expressions on binary words
and emits their literal bits directly. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau Complexity.Stream

abbrev WordFile := Reg → List Bool
abbrev WordRecord := Tag × WordFile

def forgetFile (f : WordFile) : File := fun r => value (f r)
def forgetRecord (r : WordRecord) : Record := (r.1,forgetFile r.2)
def rememberRecord (r : Record) : WordRecord := (r.1,fun k => ofNat (r.2 k))

@[simp] theorem forget_remember (r : Record) : forgetRecord (rememberRecord r) = r := by
  rcases r with ⟨tag,f⟩
  simp [forgetRecord,rememberRecord]; funext k; simp [forgetFile]

def signedExpr (f : WordFile) : Expr → WordExpr
  | .zero => .word []
  | .one => .word [true]
  | .read r => .word (f r)
  | .plus x y => .plus (signedExpr f x) (signedExpr f y)

@[simp] theorem signedExpr_value (f : WordFile) (e : Expr) :
    (signedExpr f e).denote = e.eval (forgetFile f) := by
  induction e with
  | zero => rfl
  | one => rfl
  | read _ => rfl
  | plus x y hx hy => simp [signedExpr,Expr.eval,hx,hy]

@[simp] theorem signedExpr_nodes (f : WordFile) (e : Expr) :
    (signedExpr f e).nodes = e.cost := by
  induction e with
  | zero => rfl
  | one => rfl
  | read _ => rfl
  | plus x y hx hy => simp [signedExpr,Expr.cost,WordExpr.nodes,hx,hy]

theorem signedExpr_width (f : WordFile) (e : Expr) (N : ℕ)
    (h : ∀ r, (f r).length ≤ N) :
    (signedExpr f e).width ≤ e.cost*(N+1) := by
  induction e with
  | zero => simp [signedExpr,WordExpr.width,Expr.cost]
  | one => simp [signedExpr,WordExpr.width,Expr.cost]
  | read r => exact (h r).trans (by simp [Expr.cost])
  | plus x y hx hy =>
    simp only [signedExpr,WordExpr.width,Expr.cost,Nat.add_mul,one_mul]
    omega

def writeAddress : ℕ → List Bool → List Bool → Scan (List Bool)
  | 0, _, rest => ⟨rest,1⟩
  | w+1, word, rest =>
    let step := writeAddress w word.tail (word.headD false :: rest)
    ⟨step.value,step.visits+3⟩

@[simp] theorem writeAddress_value (w : ℕ) (word rest : List Bool) :
    (writeAddress w word rest).value = ScanDigits.encode w (value word) ++ rest := by
  induction w generalizing word rest with
  | zero => rfl
  | succ w ih =>
    rw [writeAddress]
    dsimp only
    rw [ih,tail_value,head_value,ScanDigits.encode,List.append_assoc]
    rfl

theorem writeAddress_visits (w : ℕ) (word rest : List Bool) :
    (writeAddress w word rest).visits = 3*w+1 := by
  induction w generalizing word rest with
  | zero => rfl
  | succ w ih => simp only [writeAddress,ih]; omega

def signedLiteral (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr) : Scan (List Bool) :=
  let word := (signedExpr f e).encode
  let addr := writeAddress w word.value []
  ⟨true :: sign :: addr.value,word.visits+addr.visits+2⟩

@[simp] theorem signedLiteral_value (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr) :
    (signedLiteral w f sign e).value = Complexity.Stream.literalBits w (sign,e.eval (forgetFile f)) := by
  simp [signedLiteral,Complexity.Stream.literalBits]

def signedBlock (w : ℕ) (f : WordFile) (b : Block) : Scan (List Bool) :=
  let pos := Scan.bind b.pos (signedLiteral w f true)
  let neg := Scan.bind b.neg (signedLiteral w f false)
  let bits := Scan.append (Scan.append pos neg) ⟨[false],1⟩
  ⟨bits.value,bits.visits+1⟩

@[simp] theorem signedBlock_value (w : ℕ) (f : WordFile) (b : Block) :
    (signedBlock w f b).value = termBits w (rawTerm (forgetFile f) b) := by
  simp [signedBlock,termBits,rawTerm,List.append_bind,List.map_bind,Function.comp_def]

def signedRecord (w : ℕ) (r : WordRecord) : Scan (List Bool) :=
  Scan.bind (code r.1) (signedBlock w r.2)

@[simp] theorem signedRecord_value (w : ℕ) (r : WordRecord) :
    (signedRecord w r).value = recordBits w (forgetRecord r) := by
  simp [signedRecord,recordBits,rawRecord,forgetRecord,List.map_bind,Function.comp_def]

def signedStream (cells w : ℕ) (rs : List WordRecord) : Scan (List Bool) :=
  let head := writeAddress w (ofNat cells) []
  let body := Scan.bind rs (signedRecord w)
  ⟨ScanDigits.unary w ++ head.value ++ body.value,2*w+2+head.visits+body.visits⟩

@[simp] theorem signedStream_value (cells w : ℕ) (rs : List WordRecord) :
    (signedStream cells w rs).value = streamBits cells w (rs.map forgetRecord) := by
  simp [signedStream,streamBits,rowHeader,List.map_bind,Function.comp_def]

end Grid.Pipeline.Binary
