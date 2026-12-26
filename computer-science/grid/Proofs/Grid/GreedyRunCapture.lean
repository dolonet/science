import Grid.GreedyRunStackRun
import Grid.GreedyRunVirtualRun

/-! Capture the finite optimizer's output in a stack while running its
virtual-input simulation. The optimizer's writable zipper uses two
separate stacks and a single symbol in the finite control. -/
namespace Grid.GreedyRun.Capture
open ApproxRun Control

abbrev tracks := 10
abbrev Memory := Fin tracks → List Mark
abbrev left : Fin tracks := 0
abbrev right : Fin tracks := 1
abbrev output : Fin tracks := 2
abbrev arity : Fin tracks := 3
abbrev otherArity : Fin tracks := 4
abbrev raw : Fin tracks := 5
abbrev indexWord : Fin tracks := 6
abbrev tempWord : Fin tracks := 7
abbrev scratch : Fin tracks := 8
abbrev lengthStack : Fin tracks := 9

abbrev Stage (Q : Type) := (Q × Mark) ⊕ ((Q × Mark × Move × Move) ⊕ ((Q × Mark × Move) ⊕ (Q × Bool)))

def ready (q : Q) (w : Mark) : Stage Q := Sum.inl (q,w)
def pending (q : Q) (w : Mark) (m i : Move) : Stage Q := Sum.inr (Sum.inl (q,w,m,i))
def moving (q : Q) (w : Mark) (m : Move) : Stage Q := Sum.inr (Sum.inr (Sum.inl (q,w,m)))
def pulling (q : Q) (l : Bool) : Stage Q := Sum.inr (Sum.inr (Sum.inr (q,l)))

def halt (M : Control.Machine Q Mark) : Stage Q → Bool
  | .inl (q,_) => M.halt q
  | _ => false

def command (M : Control.Machine Q Mark) : Stage Q → Mark → Stacks.Op (Stage Q) Mark tracks
  | .inl (q,w),i =>
    let a := M.command q i w
    let n := pending a.next a.symbol a.workMove a.inputMove
    match a.emit with | none => .act n .stay none | some b => .push output (Mark.bit b) n
  | .inr (.inl (q,w,m,i)),_ => .act (moving q w m) i none
  | .inr (.inr (.inl (q,w,m))),_ => match m with
    | .stay => .act (ready q w) .stay none
    | .left => .push right w (pulling q true)
    | .right => .push left w (pulling q false)
  | .inr (.inr (.inr (q,l))),_ =>
    .pop (if l then left else right) (fun w => ready q (w.getD M.blank))

def machine (M : Control.Machine Q Mark) : Stacks.Machine (Stage Q) Mark tracks :=
  ⟨ready M.start M.blank,halt M,command M⟩

def memory (saved : Memory) (w : Tape Mark) (rawOut : List Bool) : Memory := fun i =>
  match i.val with | 0 => w.left | 1 => w.right | 2 => rawOut.map Mark.bit | _ => saved i

def encode (saved : Memory) (out : List Bool) (s : Config Q Mark) : Stacks.State (Stage Q) Mark tracks :=
  ⟨ready s.control s.work.cell,s.input,memory saved s.work s.out,out⟩

@[simp] theorem encode_halt (M : Control.Machine Q Mark) (saved : Memory) (out : List Bool) (s : Config Q Mark) :
    (machine M).halt (encode saved out s).control = M.halt s.control := rfl

private theorem emit_mem (saved : Memory) (w : Tape Mark) (o : List Bool) (b : Bool) :
    Function.update (memory saved w o) output (Mark.bit b::(memory saved w o) output) =
      memory saved w (b::o) := by
  funext i
  fin_cases i <;> rfl

private theorem move_mem_left (b : Mark) (saved : Memory) (w : Tape Mark) (o : List Bool) :
    Function.update (Function.update (memory saved w o) right (w.cell::w.right)) left w.left.tail =
      memory saved (w.move b .left) o := by
  funext i
  fin_cases i <;> rfl

private theorem move_mem_right (b : Mark) (saved : Memory) (w : Tape Mark) (o : List Bool) :
    Function.update (Function.update (memory saved w o) left (w.cell::w.left)) right w.right.tail =
      memory saved (w.move b .right) o := by
  funext i
  fin_cases i <;> rfl

@[simp] private theorem mem_left (saved : Memory) (w : Tape Mark) (rawOut : List Bool) :
    memory saved w rawOut left = w.left := rfl

@[simp] private theorem mem_right (saved : Memory) (w : Tape Mark) (rawOut : List Bool) :
    memory saved w rawOut right = w.right := rfl

private theorem head_as_get (xs : List Mark) (b : Mark) : xs.head?.getD b = xs.headD b := by
  cases xs <;> rfl

private theorem mem_write_center (saved : Memory) (w : Tape Mark) (a : Mark) (o : List Bool) :
    memory saved {w with cell := a} o = memory saved w o := rfl

theorem capture_one (M : Control.Machine Q Mark) (saved : Memory) (out : List Bool) (s : Config Q Mark)
    (h : M.halt s.control = false) :
    ∃ n ≤ 4, Stacks.Trace (machine M) n (encode saved out s) (encode saved out (M.step s)) := by
  let a := M.command s.control s.input.cell s.work.cell
  let interim : Stacks.State (Stage Q) Mark tracks :=
    ⟨pending a.next a.symbol a.workMove a.inputMove,s.input,memory saved s.work (Config.push a.emit s.out),out⟩
  let afterInput : Stacks.State (Stage Q) Mark tracks :=
    ⟨moving a.next a.symbol a.workMove,s.input.move a.inputMove,interim.stack,out⟩
  have hd : M.command s.control s.input.cell s.work.cell = a := rfl
  have he : (machine M).step (encode saved out s) = interim := by
    cases hx : a.emit <;>
      simp only [Stacks.Machine.step,machine,command,encode,ready,hd,hx,interim,Head.move,Config.push,emit_mem]
  have h₁ : Stacks.Trace (machine M) 1 (encode saved out s) interim := by
    rw [← he]; exact .single h
  have h₂ : Stacks.Trace (machine M) 1 interim afterInput := Stacks.Trace.single rfl
  cases hw : a.workMove with
  | stay =>
    have he : (machine M).step afterInput = encode saved out (M.step s) := by
      simp only [machine,Stacks.Machine.step,command,afterInput,moving,hw,Head.move,Config.push,
        interim,Control.Machine.step,hd,encode,Tape.move,mem_write_center]
    have h₃ : Stacks.Trace (machine M) 1 afterInput (encode saved out (M.step s)) := by
      rw [← he]; exact .single rfl
    exact ⟨3,by decide,(h₁.append h₂).append h₃⟩
  | left =>
    let third : Stacks.State (Stage Q) Mark tracks :=
      ⟨pulling a.next true,afterInput.input,Function.update interim.stack right (a.symbol::s.work.right),out⟩
    have hG : (machine M).step afterInput = third := by
      simp only [Stacks.Machine.step,machine,command,afterInput,moving,hw,third,interim,memory,right]
    have h₃ : Stacks.Trace (machine M) 1 afterInput third := by
      rw [← hG]; exact .single rfl
    have hF : (machine M).step third = encode saved out (M.step s) := by
      have hm := move_mem_left M.blank saved {s.work with cell := a.symbol} (Config.push a.emit s.out)
      simp only [Stacks.Machine.step,machine,command,third,pulling,if_true,afterInput,interim,
        Function.update_noteq (by decide : left ≠ right),Control.Machine.step,hd,hw,encode,Tape.move,mem_left,mem_right,head_as_get]
      change (⟨ready a.next (s.work.left.headD M.blank),s.input.move a.inputMove,_,out⟩ : Stacks.State (Stage Q) Mark tracks) = _
      congr 1
    have h₄ : Stacks.Trace (machine M) 1 third (encode saved out (M.step s)) := by
      rw [← hF]; exact .single rfl
    exact ⟨4,by decide,((h₁.append h₂).append h₃).append h₄⟩
  | right =>
    let third : Stacks.State (Stage Q) Mark tracks :=
      ⟨pulling a.next false,afterInput.input,Function.update interim.stack left (a.symbol::s.work.left),out⟩
    have hG : (machine M).step afterInput = third := by
      simp only [Stacks.Machine.step,machine,command,afterInput,moving,hw,third,interim,memory,left]
    have h₃ : Stacks.Trace (machine M) 1 afterInput third := by
      rw [← hG]; exact .single rfl
    have hF : (machine M).step third = encode saved out (M.step s) := by
      have hm := move_mem_right M.blank saved {s.work with cell := a.symbol} (Config.push a.emit s.out)
      simp only [Stacks.Machine.step,machine,command,third,pulling,Bool.false_eq_true,if_false,afterInput,interim,
        Function.update_noteq (by decide : right ≠ left),Control.Machine.step,hd,hw,encode,Tape.move,mem_left,mem_right,head_as_get]
      change (⟨ready a.next (s.work.right.headD M.blank),s.input.move a.inputMove,_,out⟩ : Stacks.State (Stage Q) Mark tracks) = _
      congr 1
    have h₄ : Stacks.Trace (machine M) 1 third (encode saved out (M.step s)) := by
      rw [← hF]; exact .single rfl
    exact ⟨4,by decide,((h₁.append h₂).append h₃).append h₄⟩

theorem capture_trace (M : Control.Machine Q Mark) (saved : Memory) (out : List Bool)
    {n : ℕ} {s t : Config Q Mark} (H : Steps M n s t) :
    ∃ n' ≤ 4*n, Stacks.Trace (machine M) n' (encode saved out s) (encode saved out t) := by
  induction H with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | cons h _ ih =>
    obtain ⟨a,ha,hA⟩ := capture_one M saved out _ h
    obtain ⟨b,hb,hB⟩ := ih
    exact ⟨a+b,by omega,hA.append hB⟩

end Grid.GreedyRun.Capture
