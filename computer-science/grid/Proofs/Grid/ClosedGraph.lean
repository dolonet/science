import Grid.ClosedNoGrow
import Grid.ClosedSuffix
import Grid.WriterRunGraphEdge

/-! A closed graph writer. One encoded pair is inspected at a time.
The source machine's transition table is constant program text.
Both passes enumerate pairs in the same order. -/
namespace Grid.Closed.Graph
open Code Macro Print LogGraph Complexity.Stream

abbrev Slot := Fin 96
abbrev Program := Code 96

structure Fields where
  state : Slot
  input : Slot
  head : Slot
  tape : Slot

private def first : Fields := ⟨26,27,28,29⟩
private def second : Fields := ⟨30,31,32,33⟩

-- Fixed scratch addresses for whole-word operations.
def cp (dst src : Slot) : Program := if dst = src then .skip else copyLimited src dst
def add (dst src : Slot) : Program := addFrom dst src 90
def sub (dst src : Slot) : Program := subFrom dst src 90
def mul (dst a b : Slot) : Program := times dst a b 87 88 90
def pow (dst a b : Slot) : Program := exponent dst a b 84 85 87 88 90
def div (q rem a b : Slot) : Program := quotient 81 82 a b 83 92 93 94 90 ≫ₛ cp q 81 ≫ₛ cp rem 82
def testEq (flag a b : Slot) : Program := Macro.eq flag a b 93 94
def testConst (flag a : Slot) (b : ℕ) : Program := install 91 b ≫ₛ testEq flag a 91
def loop (i n flag : Slot) (body : Program) := whileBelow i n flag 93 94 body
def inc (a : Slot) := bumpFixed a
def dec (a : Slot) := decrement a

def setup (M : LogGraph.Machine q a) : Program :=
  copyShort 0 1 ≫ₛ cp 2 1 ≫ₛ dec 2 ≫ₛ ruler 0 49 ≫ₛ countRuler 49 3 ≫ₛ
  install 4 q ≫ₛ install 5 a ≫ₛ install 46 M.factor ≫ₛ mul 6 46 3 ≫ₛ
  pow 7 5 6 ≫ₛ mul 8 6 7 ≫ₛ mul 9 1 8 ≫ₛ mul 10 4 9 ≫ₛ inc 10 ≫ₛ
  cp 12 10 ≫ₛ inc 12 ≫ₛ inc 12 ≫ₛ cp 11 12 ≫ₛ inc 11 ≫ₛ
  install 46 M.blank.val ≫ₛ cp 47 6 ≫ₛ erase 48 ≫ₛ repeatPositive 47 (mul 48 48 5 ≫ₛ add 48 46 ≫ₛ dec 47) ≫ₛ
  install 46 M.initial.val ≫ₛ mul 13 46 9 ≫ₛ add 13 48 ≫ₛ inc 13

def decode (result : Fields) (label : Slot) : Program :=
  cp 24 label ≫ₛ dec 24 ≫ₛ div result.state 25 24 9 ≫ₛ
    div result.input 24 25 8 ≫ₛ div result.head result.tape 24 7

def digit (dst t index : Slot) : Program :=
  cp 38 6 ≫ₛ dec 38 ≫ₛ sub 38 index ≫ₛ pow 39 5 38 ≫ₛ div 43 44 t 39 ≫ₛ div 44 dst 43 5

def readInput (dst address : Slot) : Program :=
  ifZero address (install dst 0) <|
    testEq 40 address 2 ≫ₛ ifPred 40 (install dst 3)
      (cp 45 address ≫ₛ dec 45 ≫ₛ seekInputBy 45 89 ≫ₛ
        .branch (.bit .input) (install dst 2) (install dst 1) ≫ₛ rewind .input)

def moveOK (flag old new : Slot) : Move → Program
  | .stay => testEq flag old new
  | .left => cp 42 new ≫ₛ inc 42 ≫ₛ testEq flag old 42
  | .right => cp 42 old ≫ₛ inc 42 ≫ₛ testEq flag new 42

def symbolNumber : InputSymbol → ℕ
  | .left => 0 | .zero => 1 | .one => 2 | .right => 3

def symbols : List InputSymbol := [.left,.zero,.one,.right]
def motions : List Move := [.left,.stay,.right]

def transitions (M : LogGraph.Machine q a) : List (Fin q × InputSymbol × Fin a × LogGraph.Instruction q a) :=
  (List.finRange q).bind (fun s => symbols.bind (fun b => (List.finRange a).bind (fun c =>
    ((List.finRange q).bind (fun t => (List.finRange a).bind (fun z =>
      motions.bind (fun i => motions.map (fun j => (s,b,c,⟨t,z,i,j⟩)))))).filter
        (fun i => decide (i.2.2.2 ∈ M.transition s b c)))))

def letterCheck (write : ℕ) : Program :=
  erase 22 ≫ₛ setPred 41 true ≫ₛ loop 22 6 23
    (ifPred 41 (digit 37 second.tape 22 ≫ₛ testEq 40 22 first.head ≫ₛ
      ifPred 40 (install 36 write) (digit 36 first.tape 22) ≫ₛ testEq 41 36 37) .skip)

def require : List Program → Program → Program
  | [],p => p
  | a::t,p => a ≫ₛ ifPred 40 (require t p) .skip

def transitionCheck (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) : Program :=
  require [testConst 40 first.state s.val, testConst 40 34 (symbolNumber b),
    testConst 40 35 c.val, testConst 40 second.state ins.state.val,
    moveOK 40 first.input second.input ins.inputMove,moveOK 40 first.head second.head ins.workMove]
    (letterCheck ins.write.val ≫ₛ ifPred 41 (setPred 21 true) .skip)

def check (M : LogGraph.Machine q a) : Program := setPred 21 false ≫ₛ ifZero 17 .skip
  (decode first 17 ≫ₛ ifZero 18
    (commands ((List.finRange q).map (fun i => if i ∈ M.accepting then
      testConst 40 first.state i.val ≫ₛ ifPred 40 (setPred 21 true) .skip else .skip)))
    (decode second 18 ≫ₛ readInput 34 first.input ≫ₛ digit 35 first.tape first.head ≫ₛ
      commands ((transitions M).map (fun (s,b,c,ins) => ifPred 21 .skip (transitionCheck s b c ins)))))

def printer : Workspace 96 := ⟨54,55,56,90,fun d => ⟨57+d%24,by have := Nat.mod_lt d (by decide : 0 < 24); omega⟩⟩

def fields (j a b : Slot) : Reg → Slot
  | .m => 10 | .k => 14 | .j => j | .a => a | .b => b | .c => 14

def deliver (print : Bool) (tag : Tag) (f : Reg → Slot) : Program :=
  if print then Print.record printer f tag else recordCount 50 tag

def replay (print : Bool) (M : LogGraph.Machine q a) : Program :=
  deliver print .start (fields 14 14 14) ≫ₛ erase 16 ≫ₛ loop 16 12 23 (deliver print .guard (fields 16 14 14)) ≫ₛ
  deliver print .ends (fields 14 13 14) ≫ₛ erase 17 ≫ₛ loop 17 10 19
    (erase 18 ≫ₛ loop 18 10 20 (check M ≫ₛ ifPred 21 (deliver print .graph (fields 14 17 18)) .skip))

def body (M : LogGraph.Machine q a) : Program :=
  setup M ≫ₛ replay false M ≫ₛ cp 51 11 ≫ₛ add 51 50 ≫ₛ inc 51 ≫ₛ inc 51 ≫ₛ inc 51 ≫ₛ
    headerBits printer 51 50 11 52 53 23 93 94 ≫ₛ cp 52 51 ≫ₛ inc 52 ≫ₛ inc 52 ≫ₛ markWidth 52 56 ≫ₛ replay true M

def scale (M : LogGraph.Machine q a) : ℕ := 2*(q+M.factor+1+(a*M.factor+2))+24

def program (M : LogGraph.Machine q a) : Program := withFrame 0 (scale M) (body M)

@[simp] theorem cp_noExtend (i j : Slot) : (cp i j).noExtend = true := by
  by_cases h : i = j <;> simp [cp,h,Code.noExtend]

@[simp] theorem div_noExtend (q rem a b : Slot) : (div q rem a b).noExtend = true := by
  simp [div,Code.noExtend,Atom.noExtend]

@[simp] theorem setup_noExtend (M : LogGraph.Machine q a) : (setup M).noExtend = true := by
  simp [setup,add,sub,mul,pow,inc,dec,Code.noExtend,Atom.noExtend]

@[simp] theorem decode_noExtend (out : Fields) (i : Slot) : (decode out i).noExtend = true := by
  simp [decode,dec,Code.noExtend,Atom.noExtend]

@[simp] theorem digit_noExtend (i j k : Slot) : (digit i j k).noExtend = true := by
  simp [digit,dec,sub,pow,Code.noExtend,Atom.noExtend]

@[simp] theorem readInput_noExtend (i j : Slot) : (readInput i j).noExtend = true := by
  simp [readInput,dec,testEq,Code.noExtend,Atom.noExtend]

@[simp] theorem moveOK_noExtend (i j k : Slot) (d : Move) : (moveOK i j k d).noExtend = true := by
  cases d <;> simp [moveOK,testEq,inc,Code.noExtend,Atom.noExtend]

@[simp] theorem letterCheck_noExtend (i : ℕ) : (letterCheck i).noExtend = true := by
  simp [letterCheck,loop,testEq,Code.noExtend,Atom.noExtend]

theorem require_noExtend (l : List Program) (h : ∀ a ∈ l, a.noExtend = true) (p : Program) (hp : p.noExtend = true) :
    (require l p).noExtend = true := by
  induction l with
  | nil => exact hp
  | cons a t ih =>
    simp [require,Code.noExtend,h a (List.mem_cons_self _ _),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

@[simp] theorem transitionCheck_noExtend (s : Fin q) (b : InputSymbol) (c : Fin a) (ins : LogGraph.Instruction q a) :
    (transitionCheck s b c ins).noExtend = true := by
  apply require_noExtend
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [testConst,testEq,Code.noExtend,Atom.noExtend]
  · simp [Code.noExtend,Atom.noExtend]

@[simp] theorem check_noExtend (M : LogGraph.Machine q a) : (check M).noExtend = true := by
  have h₁ : ∀ i : Fin q, (if i ∈ M.accepting then
      testConst 40 first.state i.val ≫ₛ ifPred 40 (setPred 21 true) .skip else .skip).noExtend = true := by
    intro i
    by_cases h : i ∈ M.accepting <;> simp [h,testConst,testEq,Code.noExtend,Atom.noExtend]
  have h₂ : ∀ i : Fin q × InputSymbol × Fin a × LogGraph.Instruction q a,
      (ifPred 21 .skip (transitionCheck i.1 i.2.1 i.2.2.1 i.2.2.2)).noExtend = true := by
    intro i
    rw [ifPred_noExtend,transitionCheck_noExtend]
    rfl
  have h₃ := mapped_noExtend (List.finRange q) _ (fun i _ => h₁ i)
  have h₄ := mapped_noExtend (transitions M) _ (fun i _ => h₂ i)
  simp [check,Code.noExtend,Atom.noExtend,h₃,h₄]

@[simp] theorem deliver_noExtend (b : Bool) (tag : Tag) (f : Reg → Slot) : (deliver b tag f).noExtend = true := by
  cases b <;> simp [deliver]

theorem seq_closed {p q : Program} (hp : p.noExtend = true) (hq : q.noExtend = true) :
    (p ≫ₛ q).noExtend = true := by
  change (p.noExtend && q.noExtend) = true
  rw [hp,hq]
  rfl

theorem loop_closed (i n flag : Slot) (p : Program) (hp : p.noExtend = true) :
    (loop i n flag p).noExtend = true := (whileBelow_noExtend ..).trans hp

@[simp] theorem replay_noExtend (b : Bool) (M : LogGraph.Machine q a) : (replay b M).noExtend = true := by
  have h : (ifPred 21 (deliver b .graph (fields 14 17 18)) .skip).noExtend = true := by
    rw [ifPred_noExtend,deliver_noExtend]
    rfl
  exact seq_closed (deliver_noExtend ..) (seq_closed (erase_noExtend _) (seq_closed
    (loop_closed _ _ _ _ (deliver_noExtend ..)) (seq_closed (deliver_noExtend ..)
      (seq_closed (erase_noExtend _) (loop_closed _ _ _ _ (seq_closed (erase_noExtend _)
        (loop_closed _ _ _ _ (seq_closed (check_noExtend M) h))))))))

@[simp] theorem body_noExtend (M : LogGraph.Machine q a) : (body M).noExtend = true := by
  unfold body
  apply seq_closed (setup_noExtend M)
  apply seq_closed (replay_noExtend false M)
  apply seq_closed (cp_noExtend ..)
  apply seq_closed (addFrom_noExtend ..)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (headerBits_noExtend ..)
  apply seq_closed (cp_noExtend ..)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  exact seq_closed (markWidth_noExtend ..) (replay_noExtend true M)

theorem space (M : LogGraph.Machine q a) (input : List Bool) {out : List Bool} {u : State 96}
    (h : (program M).compile.Path ⟨0,Store.start 96 input⟩ out u) :
    Grid.Closed.Machine.cells u.store ≤ 96*(max 1 (scale M)*(input.length+2).size+1) :=
  prepare_suffix_prefix 0 (scale M) input (body M) (body_noExtend M) h

end Grid.Closed.Graph
