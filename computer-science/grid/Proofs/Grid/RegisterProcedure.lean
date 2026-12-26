import Grid.RegisterBranch
import Grid.FlowStream

/-! A finite controller over scalar expressions. The witness is a
one-way stream. Only the path controller uses a short record. The two
polynomial-space modes may also use a vector of input-dependent length. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical
open Scan (Engine Fold)
variable {e : Engine}

abbrev Step := ReaderStep Bool

def Expr.test (p : Expr) (s : Store) := decide (p.eval s = 1)

def packet (s : Store) (v : ℕ) (xs : Bits) : Store :=
  {(s.push v).push xs.length with vector := xs}

def scan (s : Store) (p : Expr) (width cap : ℕ) : ℕ → ℕ → Bits → ℕ × Bits
  | 0,v,w => (v,w)
  | j+1,v,w =>
    let t := p.eval (packet s v (w.take width))
    scan s p width cap j (min cap t) (w.drop width)

def round (s : Store) (p : Expr) (n : ℕ) (xs : Bits) : Bits :=
  List.ofFn fun i : Fin n => p.test ({s with vector := xs}.push i.val)

def rounds (s : Store) (p : Expr) (n : ℕ) : ℕ → Bits → Bits
  | 0,xs => xs
  | j+1,xs => rounds s p n j (round s p n xs)

inductive Procedure : Engine → Type
  | base {e} (p : Expr) : Procedure e
  | flip {e} (p : Procedure e) : Procedure e
  | fork {e} (both : Bool) (p q : Procedure e) : Procedure e
  | branch {e} (c : Expr) (p q : Procedure e) : Procedure e
  | many {e} (f : Fold) (n : Expr) (p : Procedure e) : Procedure e
  | path (count padding ruler cap start body accept : Expr) : Procedure .path
  | image (n p : Expr) : Procedure .counterexample
  | vector {k} (n count update accept : Expr) : Procedure (.horn k)

def Procedure.eval : {e : Engine} → Procedure e → Store → Step
  | _,.base p,s => ReaderStep.bit (p.test s)
  | _,.flip p,s => fun w => let x := p.eval s w; (!x.1,x.2)
  | _,.fork both p q,s => ReaderStep.join both (p.eval s) (q.eval s)
  | _,.branch c p q,s => if c.test s then p.eval s else q.eval s
  | _,.many f n p,s =>
    ReaderStep.loop f (fun i : Fin (n.eval s) => p.eval (s.push i.val)) _ le_rfl
  | _,.path count padding ruler cap start body accept,s => fun w =>
    let width := CircuitRun.binarySize (ruler.eval s) + 2
    let x := scan s body width (cap.eval s) (count.eval s) (start.eval s) w
    (accept.test (s.push x.1),x.2.drop (width * padding.eval s))
  | _,.image n p,s => fun w =>
    let m := n.eval s
    (p.test {s with vector := w.take m},w.drop m)
  | _,.vector n count update accept,s =>
    let m := n.eval s
    let v := rounds s update m (count.eval s) (List.replicate m false)
    ReaderStep.bit (accept.test {s with vector := v})

def Runs (e : Engine) (C : Context ι) (f : ι → Step) :=
  ∃ p : Procedure e, ∀ i, p.eval (C i) = f i

end Grid.Register
