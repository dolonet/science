import Grid.ClosedOps
import Grid.WriterRunBook

/-! BookTape printing by finite control. Headers are unary words;
reference fields use the prefix of a padded word selected by a ruler.
Record expressions and the sign-list shapes are static program data. -/
namespace Grid.Closed
open Code CircuitTape Complexity.Stream

namespace Macro

def unaryFrom (src temp : Fin r) : Code r := copyLimited src temp ≫ₛ unary temp

def fixedBits (bits : List Bool) : Code r := commands (bits.map emit)

def markWidth (src dest : Fin r) : Code r :=
  erase dest ≫ₛ advance (.work src) ≫ₛ advance (.work dest) ≫ₛ move (.work src) .left ≫ₛ move (.work dest) .left ≫ₛ
    .repeatWhile (.and (.not (.first (.work src))) (.not (.bit (.work src))))
      (move (.work src) .left ≫ₛ move (.work dest) .left) ≫ₛ
    put dest true ≫ₛ
    .repeatWhile (.not (.first (.work src))) (move (.work src) .left ≫ₛ move (.work dest) .left ≫ₛ put dest true)

def countRuler (src dest : Fin r) : Code r :=
  erase dest ≫ₛ .repeatWhile (.bit (.work src)) (bumpFixed dest ≫ₛ move (.work src) .right) ≫ₛ rewind (.work src)

theorem fixedBits_eval (s : Store r) (bits : List Bool) : Eval (fixedBits bits) s bits s := by
  induction bits with
  | nil => exact .skip _
  | cons b t ih => exact (Eval.atom (.emit b) s).seq ih

theorem unaryFrom_eval (s : Store r) {i j : Fin r} (h : i ≠ j) (b d : List Bool) (hc : b.length = d.length) :
    Eval (unaryFrom i j) ((s.setHead (.work i) (Tape.start b)).setHead (.work j) (Tape.start d))
      (Grid.ScanDigits.unary (littleValue b))
      ((s.setHead (.work i) (Tape.start b)).setHead (.work j) (Tape.start (List.replicate b.length false))) := by
  have h₁ := copy_eval s (.work i) j (fun he => h (Head.work.inj he)) b d hc
  have h₂ := unary_eval (s.setHead (.work i) (Tape.start b)) j b
  exact h₁.seq h₂

end Macro

namespace Print
open Macro

structure Workspace (r : ℕ) where
  word : Fin r
  scratch : Fin r
  ruler : Fin r
  addend : Fin r
  exprStack : ℕ → Fin r

def expression (p : Workspace r) (f : Reg → Fin r) : Expr → ℕ → Fin r → Code r
  | .zero,_,dst => install dst 0
  | .one,_,dst => install dst 1
  | .read a,_,dst => copyLimited (f a) dst
  | .plus x y,depth,dst => expression p f x (depth+1) dst ≫ₛ
      expression p f y (depth+1) (p.exprStack depth) ≫ₛ addFrom dst (p.exprStack depth) p.addend

def side (p : Workspace r) (f : Reg → Fin r) (tag : Bool) (es : List Expr) : Code r :=
  emit tag ≫ₛ install p.word es.length ≫ₛ prefixBy p.word p.ruler ≫ₛ
    commands (es.map (fun e => expression p f e 0 p.word ≫ₛ prefixBy p.word p.ruler))

def row (p : Workspace r) (f : Reg → Fin r) (b : Block) : Code r :=
  emit true ≫ₛ side p f false b.pos ≫ₛ side p f true b.neg

def record (p : Workspace r) (f : Reg → Fin r) (tag : Tag) : Code r :=
  commands ((code tag).map (row p f))

def recordCount (counter : Fin r) (tag : Tag) : Code r :=
  commands ((code tag).map (fun _ => bumpFixed counter))

def header (p : Workspace r) (B terms n width : Fin r) : Code r :=
  unaryFrom B p.scratch ≫ₛ unaryFrom terms p.scratch ≫ₛ fixedBits [true,false] ≫ₛ
    unaryFrom n p.scratch ≫ₛ unaryFrom width p.scratch

def cells (p : Workspace r) (n i flag t u : Fin r) : Code r :=
  erase i ≫ₛ whileBelow i n flag t u (copyLimited i p.word ≫ₛ bumpFixed p.word ≫ₛ prefixBy p.word p.ruler)

def headerBits (p : Workspace r) (B terms n coordWidth i flag t u : Fin r) : Code r :=
  markWidth n p.ruler ≫ₛ countRuler p.ruler coordWidth ≫ₛ header p B terms n coordWidth ≫ₛ cells p n i flag t u

end Print
end Grid.Closed
