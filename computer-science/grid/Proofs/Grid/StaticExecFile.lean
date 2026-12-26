import Grid.StaticExecMain

/-! Finite executable for an arbitrary bit string. The compiler takes
only a sign/width convention and the requested class. Data, dimension
and witness are supplied after the executable has been fixed. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

open Run
open Dispatch (Machine Action steps output)
variable (A : Input B d m t)

open Recognize (Target property figure code TargetLanguage Yes)
open RectReader (anyWidth signsAtMost widthAtMost)

inductive Limit
  | signs (i j : ℕ)
  | widthTwo
  | widthThree
  | any

def Limit.policy : Limit → Recognize.Policy
  | .signs i j => signsAtMost i j
  | .widthTwo => widthAtMost 2
  | .widthThree => widthAtMost 3
  | .any => anyWidth

def Limit.method : Limit → Method
  | .signs i j => signedMethod i j
  | .widthTwo => .inr .two
  | .widthThree | .any => .inr .general

structure File where
  limit : Limit
  engine : Engine
  grade : ℕ
  root : Script 0 0

def compile (l : Limit) (k : Engine) (p : Program) : File :=
  ⟨l,k,rank p,program k p⟩

def File.eval (P : File) (bits w : List Bool) : Bool :=
  if h : RectReader.valid P.limit.policy bits then
    let i := read bits (accepts_layout h)
    let z := Focus.start (Env.ofSub empty) P.root
    let t := steps bits.length P.grade
    output (untilReturn i (fun _ => false) (base i) (invoke i P.engine) z t (.enter [],w)).1
  else P.engine.reverse

theorem eval_eq (l : Limit) (k : Engine) (p : Program) (bits w : List Bool) :
    (compile l k p).eval bits w = Recognize.test l.policy k p bits w := by
  rw [Recognize.test,← checked_eq]
  unfold File.eval compile checked
  dsimp only
  split <;> rfl

def File.witnesses (P : File) (x : List Bool) :=
  ∃ w : List Bool, w.length ≤ Wire.certificateLimit x.length P.grade ∧ P.eval x w = true

def machine (l : Limit) (k : Target) :=
  compile l (mode l.method) (code l.method k)

theorem exec (l : Limit) (k : Target) (x : List Bool) :
    let P := machine l k
    (P.witnesses x ↔ sense P.engine (TargetLanguage l.policy k x)) ∧
      ((P.engine = .plain ∨ ∃ h, P.engine = .horn h) →
        (P.eval x [] = true ↔ TargetLanguage l.policy k x)) := by
  have H : Recognize.Decision l.policy (mode l.method) (code l.method k) (property k) := by
    cases l with
    | signs i j => exact Recognize.upper.1 k i j
    | widthTwo => exact Recognize.upper.2.1 k
    | widthThree => exact Recognize.upper.2.2.1 k
    | any => exact Recognize.upper.2.2.2.1 k
  dsimp only [machine,File.witnesses]
  simp only [eval_eq]
  exact H x

def figureFile := compile .any .plain figureProgram

theorem figure_exec (x : List Bool) :
    figureFile.eval x [] = true ↔ Yes anyWidth Recognize.figure x := by
  rw [figureFile,eval_eq]
  exact (Recognize.upper.2.2.2.2 x).2 (.inl rfl)

end Grid.Physical.Static
