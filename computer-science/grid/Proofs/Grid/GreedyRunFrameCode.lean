import Grid.GreedyRunHeaderPrint

/-! Scan the captured template frames and emit ordinary DNF terms.
The arity is preserved in two unary stacks. The literal index has the
fixed binary width printed by HeaderPrint. -/
namespace Grid.GreedyRun.FrameCode
open ApproxRun Complexity Complexity.Stream ScanDigits Control
open Capture (Memory tracks arity otherArity indexWord tempWord raw scratch)
open Stacks (Trace)

abbrev Label := (Fin 17 × Bool) ⊕ (Increment.Label ⊕ (Fin 4 × TransferStack.Label))

def pc (i : Fin 17) : Label := Sum.inl (i,false)
def start : Label := pc 0
def firstSkip : Label := pc 1
def loop : Label := pc 2
def recordPair : Label := pc 3
def readPos : Label := pc 4
def readNeg (p : Bool) : Label := Sum.inl (5,p)
def literalMark (p : Bool) : Label := Sum.inl (6,p)
def literalSign (p : Bool) : Label := Sum.inl (7,p)
def skip0 : Label := pc 8
def skip1 : Label := pc 9
def skip2 : Label := pc 10
def skip3 : Label := pc 11
def restore : Label := pc 12
def restorePush : Label := pc 13
def skipStart : Label := pc 14
def termEnd : Label := pc 15
def done : Label := pc 16

def increment (q : Increment.Label) : Label := Sum.inr (Sum.inl q)
def transfer (j : Fin 4) (q : TransferStack.Label) : Label := Sum.inr (Sum.inr (j,q))

def route (i : Fin 4) : Fin tracks × Fin tracks × TransferStack.Action := match i.val with
  | 0 => (indexWord,tempWord,TransferStack.silent)
  | 1 => (tempWord,indexWord,TransferStack.echo)
  | 2 => (indexWord,tempWord,TransferStack.zeroSilent)
  | _ => (tempWord,indexWord,TransferStack.silent)

def returnTo (j : Fin 4) : Label := match j.val with
  | 0 => transfer 1 TransferStack.start
  | 1 => increment Increment.scan
  | 2 => transfer 3 TransferStack.start
  | _ => start

def sub (j : Fin 4) := TransferStack.machine (route j).1 (route j).2.1 (route j).2.2

def machine : Stacks.Machine Label Mark tracks where
  start := start
  halt q := match q with | .inl (q,_) => q.val == 16 | _ => false
  command q i := match q with
    | .inl (q,b) => match q.val with
      | 0 => .pop raw (fun x => match x with | none => done | some _ => firstSkip)
      | 1 => .pop raw (fun _ => loop)
      | 2 => .pop arity (fun x => match x with | none => skip0 | some _ => recordPair)
      | 3 => .push otherArity .one readPos
      | 4 => .pop raw (fun x => readNeg (TransferStack.bitOf (x.getD .zero)))
      | 5 => .pop raw (fun x => if b || TransferStack.bitOf (x.getD .zero) then literalMark b else increment Increment.scan)
      | 6 => .act (literalSign b) .stay (some true)
      | 7 => .act (transfer 0 TransferStack.start) .stay (some b)
      | 8 => .pop raw (fun _ => skip1)
      | 9 => .pop raw (fun _ => skip2)
      | 10 => .pop raw (fun _ => skip3)
      | 11 => .pop raw (fun _ => restore)
      | 12 => .pop otherArity (fun x => match x with | none => termEnd | some _ => restorePush)
      | 13 => .push arity .one skipStart
      | 14 => .pop raw (fun _ => restore)
      | 15 => .act (transfer 2 TransferStack.start) .stay (some false)
      | _ => .act done .stay none
    | .inr (.inl q) => if (Increment.machine indexWord scratch).halt q then .act loop .stay none
      else ((Increment.machine indexWord scratch).command q i).map increment
    | .inr (.inr (j,q)) => if (sub j).halt q then .act (returnTo j) .stay none
      else ((sub j).command q i).map (transfer j)

def config (q : Label) (h : Head) (mem : Memory) (out : List Bool) : Stacks.State Label Mark tracks :=
  ⟨q,h,mem,out⟩

private theorem route_ne (j : Fin 4) : (route j).1 ≠ (route j).2.1 := by fin_cases j <;> decide

def stageMem (j : Fin 4) (mem : Memory) : Memory :=
  TransferStack.mem (route j).1 (route j).2.1 mem []
    (((mem (route j).1).map (route j).2.2.copy).reverse++mem (route j).2.1)

def stageOut (j : Fin 4) (mem : Memory) (out : List Bool) : List Bool :=
  ((mem (route j).1).filterMap (route j).2.2.emit).reverse++out

theorem transfer_trace (j : Fin 4) (h : Head) (mem : Memory) (out : List Bool) :
    Trace machine (3*(mem (route j).1).length+2) (config (transfer j TransferStack.start) h mem out)
      (config (returnTo j) h (stageMem j mem) (stageOut j mem out)) := by
  have H := TransferStack.transfer_actual _ _ (route_ne j) (route j).2.2 mem h out
  have HH := H.map machine (transfer j) (fun q i hq => by simp [machine,transfer,hq,sub] at *)
  have he : machine.step (config (transfer j TransferStack.finish) h (stageMem j mem) (stageOut j mem out)) =
      config (returnTo j) h (stageMem j mem) (stageOut j mem out) := rfl
  have hend : Trace machine 1 _ _ := Trace.single (s:=config (transfer j TransferStack.finish) h (stageMem j mem) (stageOut j mem out)) rfl
  rw [he] at hend
  exact HH.append hend

theorem increment_trace (h : Head) (mem : Memory) (out : List Bool) (bits : List Bool)
    (hr : mem indexWord = bits.map Mark.bit) (hs : mem scratch = []) :
    ∃ k ≤ 4*bits.length+4, Trace machine k (config (increment Increment.scan) h mem out)
      (config loop h (Function.update mem indexWord ((Increment.inc bits).map Mark.bit)) out) := by
  obtain ⟨k,hk,hK⟩ := Increment.increment_actual indexWord scratch (by decide) mem h out bits hr hs
  have hh := hK.map machine increment (fun q i hq => by simp [machine,increment,hq])
  have hf : Trace machine 1 (config (increment Increment.done) h
      (Function.update mem indexWord ((Increment.inc bits).map Mark.bit)) out)
      (config loop h (Function.update mem indexWord ((Increment.inc bits).map Mark.bit)) out) := .single rfl
  exact ⟨k+1,by omega,hh.append hf⟩

end Grid.GreedyRun.FrameCode
