import Grid.FiniteCollection

/-! Read one self-delimiting binary field in the finite program model.
The clock is the existing input list. The state retains an unread
suffix and a reverse digit prefix, and stops changing at a delimiter
or a malformed token. -/
namespace Grid.FixedParse
open FiniteProgram FiniteProgram.Realized
abbrev Bits := List Bool
abbrev Field := Bits × Bits
abbrev Cursor := Option (Bool × Bits × Bits)

def pairAt : Bits → Option (Bool × Bool × Bits)
  | a::b::t => some (a,b,t)
  | _ => none

private theorem pairAt_code : Realized pairAt := by
  have h : Realized (fun z : Bits × (Bool × Bits) =>
      match pairAt z.2.2 with | _ => match z.2.2 with
        | [] => none | b::t => some (z.2.1,b,t)) := by
    apply ((snd.right.split).casesOpt (const none) ((fst.right.left.pair snd).wrap)).congr
    intro x
    cases x.2.2 <;> rfl
  apply (ident.split.casesOpt (const none) h).congr
  intro x
  rcases x with _|⟨a,_|⟨b,t⟩⟩ <;> rfl

def consumeToken (rev : Bits) : Bool × Bool × Bits → Cursor
  | (false,b,t) => some (false,b::rev,t)
  | (true,true,t) => some (true,rev,t)
  | (true,false,_) => none

private theorem token_code : Realized (fun x : Bits × (Bool × Bool × Bits) => consumeToken x.1 x.2) := by
  apply (snd.left.branch (snd.right.left.branch
    (((const true).pair (fst.pair snd.right.right)).wrap) (const none))
    (((const false).pair ((snd.right.left.cons fst).pair snd.right.right)).wrap)).congr
  intro x
  rcases x with ⟨rev,a,b,t⟩
  cases a <;> cases b <;> rfl

def advance : Cursor → Cursor
  | none => none
  | some (true,rev,bits) => some (true,rev,bits)
  | some (false,rev,bits) => (pairAt bits).bind (consumeToken rev)

private theorem advance_code : Realized advance := by
  have h : Realized (fun x : Cursor × (Bool × Bits × Bits) =>
      if x.2.1 then some x.2 else (pairAt x.2.2.2).bind (consumeToken x.2.2.1)) := by
    apply (snd.left.branch snd.wrap ?_)
    apply ((pairAt_code.comp snd.right.right).casesOpt (const none)
      (token_code.comp (fst.right.right.left.pair snd))).congr
    intro x
    cases pairAt x.2.2.2 <;> rfl
  apply (ident.casesOpt (const none) h).congr
  intro s
  rcases s with _|⟨b,rev,t⟩ <;> first | rfl | cases b <;> rfl

private theorem advance_width (s : Cursor) : width (advance s) ≤ width s := by
  rcases s with _|⟨b,rev,t⟩
  · exact le_rfl
  · cases b with
    | true => exact le_rfl
    | false =>
      rcases t with _|⟨a,_|⟨b,t⟩⟩
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · cases a <;> cases b <;> simp [advance,pairAt,consumeToken] <;> omega

def finish : Cursor → Option Field
  | some (true,rev,rest) => some (rev.reverse,rest)
  | _ => none

private theorem finish_code : Realized finish := by
  apply (ident.casesOpt (const none) (snd.left.branch ((snd.right.left.reverse.pair snd.right.right).wrap)
    (const none))).congr
  intro s
  rcases s with _|⟨b,rev,rest⟩ <;> first | rfl | cases b <;> rfl

def run (clock : Bits) (s : Cursor) := clock.foldl (fun u _ => advance u) s

private theorem absorbing (clock : Bits) (s : Cursor) (h : advance s = s) : run clock s = s := by
  induction clock with
  | nil => rfl
  | cons b t ih => rw [run,List.foldl_cons,h]; exact ih

private theorem exact_run (clock bits rev : Bits) (h : bits.length ≤ clock.length) :
    finish (run clock (some (false,rev,bits))) =
      (Pipeline.splitOutput bits).map (fun p => (rev.reverse ++ p.1,p.2)) := by
  induction clock generalizing bits rev with
  | nil =>
    have he : bits = [] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst bits
    rfl
  | cons k clock ih =>
    rw [run,List.foldl_cons]
    rcases bits with _|⟨a,_|⟨b,t⟩⟩
    · exact congrArg finish (absorbing clock none rfl)
    · cases a <;> exact congrArg finish (absorbing clock none rfl)
    · cases a with
      | false =>
        have ht : t.length ≤ clock.length := by simp only [List.length_cons] at h; omega
        change finish (run clock (some (false,b::rev,t))) = _
        rw [ih t _ ht,Pipeline.splitOutput]
        cases Pipeline.splitOutput t with
        | none => rfl
        | some a => simp [List.reverse_cons,List.append_assoc]
      | true =>
        cases b with
        | false => exact congrArg finish (absorbing clock none rfl)
        | true =>
          change finish (run clock (some (true,rev,t))) = _
          rw [absorbing clock _ rfl]
          simp [finish,Pipeline.splitOutput]

def splitField (x : Bits) : Option Field := finish (run x (some (false,[],x)))

theorem splitField_eq (x : Bits) : splitField x = Pipeline.splitOutput x := by
  rw [splitField,exact_run _ _ _ le_rfl]
  cases Pipeline.splitOutput x <;> simp

theorem splitField_code : Realized splitField := by
  have h : Increments (fun p : Bits × Bool × Cursor => advance p.2.2) 0 0 := by
    intro x b s
    simpa using advance_width s
  exact finish_code.comp (ident.fold (((const false).pair ((const ([] : Bits)).pair ident)).wrap)
    (advance_code.comp snd.right) h)

theorem readWord_code : Realized BudgetVerify.readWord := by
  apply (splitField_code.casesOpt (const none)
    ((snd.left.eqBits snd.left.little.digits).branch snd.wrap (const none))).congr
  intro x
  rw [splitField_eq, BudgetVerify.readWord]
  cases Pipeline.splitOutput x with
  | none => rfl
  | some a =>
    obtain ⟨ds,t⟩ := a
    simp only [decide_eq_true_eq,Bind.bind,Option.some_bind]

end Grid.FixedParse
