import Grid.GreedyRunFrameLiteral

/-! Read the interior pairs in their input order, maintaining a
binary literal index and moving one unary arity token for each pair. -/
namespace Grid.GreedyRun.FrameCode
open ApproxRun Complexity Complexity.Stream ScanDigits Control Pipeline.Binary
open Capture (Memory tracks arity otherArity indexWord tempWord raw scratch)
open Stacks (Trace)

def mem (saved : Memory) (n held : ℕ) (digits bits : List Bool) : Memory :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update saved
    arity (List.replicate n Mark.one)) otherArity (List.replicate held Mark.one)) raw (bits.map Mark.bit))
    indexWord (digits.map Mark.bit)) tempWord []) scratch []

def state (q : Label) (saved : Memory) (h : Head) (out : List Bool)
    (n held : ℕ) (digits bits : List Bool) := config q h (mem saved n held digits bits) out

@[simp] theorem mem_arity (saved : Memory) (n held : ℕ) (digits bits : List Bool) :
    mem saved n held digits bits arity = List.replicate n Mark.one := rfl
@[simp] theorem mem_held (saved : Memory) (n held : ℕ) (digits bits : List Bool) :
    mem saved n held digits bits otherArity = List.replicate held Mark.one := rfl
@[simp] theorem mem_raw (saved : Memory) (n held : ℕ) (digits bits : List Bool) :
    mem saved n held digits bits raw = bits.map Mark.bit := rfl
@[simp] theorem mem_index (saved : Memory) (n held : ℕ) (digits bits : List Bool) :
    mem saved n held digits bits indexWord = digits.map Mark.bit := rfl
@[simp] theorem mem_temp (saved : Memory) (n held : ℕ) (digits bits : List Bool) : mem saved n held digits bits tempWord = [] := rfl
@[simp] theorem mem_scratch (saved : Memory) (n held : ℕ) (digits bits : List Bool) : mem saved n held digits bits scratch = [] := rfl

theorem up_arity (saved : Memory) (n held n' : ℕ) (digits bits : List Bool) :
    Function.update (mem saved n held digits bits) arity (List.replicate n' Mark.one) = mem saved n' held digits bits := by
  funext i
  fin_cases i <;> rfl

theorem up_held (saved : Memory) (n held held' : ℕ) (digits bits : List Bool) :
    Function.update (mem saved n held digits bits) otherArity (List.replicate held' Mark.one) = mem saved n held' digits bits := by
  funext i
  fin_cases i <;> rfl

theorem up_raw (saved : Memory) (n held : ℕ) (digits bits bits' : List Bool) :
    Function.update (mem saved n held digits bits) raw (bits'.map Mark.bit) = mem saved n held digits bits' := by
  funext i
  fin_cases i <;> rfl

theorem up_index (saved : Memory) (n held : ℕ) (digits bits digits' : List Bool) :
    Function.update (mem saved n held digits bits) indexWord (digits'.map Mark.bit) = mem saved n held digits' bits := by
  funext i
  fin_cases i <;> rfl

private theorem bitOf_mark (b : Bool) : TransferStack.bitOf (Mark.bit b) = b := by cases b <;> rfl

def pending (p q : Bool) : Label := if p || q then literalMark p else increment Increment.scan

theorem pair_prefix (saved : Memory) (h : Head) (out : List Bool) (n held : ℕ)
    (digits bits : List Bool) (p q : Bool) :
    Trace machine 4 (state loop saved h out (n+1) held digits (p::q::bits))
      (state (pending p q) saved h out n (held+1) digits bits) := by
  let a := state recordPair saved h out n held digits (p::q::bits)
  let b := state readPos saved h out n (held+1) digits (p::q::bits)
  let c := state (readNeg p) saved h out n (held+1) digits (q::bits)
  let d := state (pending p q) saved h out n (held+1) digits bits
  have e₁ : machine.step (state loop saved h out (n+1) held digits (p::q::bits)) = a := by
    simp only [Stacks.Machine.step,machine,state,loop,pc,config,mem_arity,List.replicate_succ,List.head?_cons,
      List.tail_cons,up_arity,a]
  have e₂ : machine.step a = b := by
    simp only [Stacks.Machine.step,machine,state,a,b,recordPair,pc,config,mem_held,← List.replicate_succ,up_held]
  have e₃ : machine.step b = c := by
    simp only [Stacks.Machine.step,machine,state,b,c,readPos,pc,config,mem_raw,List.map_cons,List.head?_cons,
      Option.getD_some,bitOf_mark,List.tail_cons]
    rw [← List.map_cons,up_raw]
  have e₄ : machine.step c = d := by
    simp only [Stacks.Machine.step,machine,state,c,d,readNeg,config,mem_raw,List.map_cons,List.head?_cons,
      Option.getD_some,bitOf_mark,List.tail_cons,up_raw,pending]
  have h₁ : Trace machine 1 _ a := by rw [← e₁]; exact .single rfl
  have h₂ : Trace machine 1 a b := by rw [← e₂]; exact .single rfl
  have h₃ : Trace machine 1 b c := by rw [← e₃]; exact .single rfl
  have h₄ : Trace machine 1 c d := by rw [← e₄]; exact .single rfl
  exact ((h₁.append h₂).append h₃).append h₄

def pairBits : List (Bool × Bool) → List Bool
  | [] => []
  | (p,q)::bs => p::q::pairBits bs

@[simp] theorem pairBits_length (xs : List (Bool × Bool)) : (pairBits xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => obtain ⟨p,q⟩ := a; simp [pairBits,ih]; omega

def bodyBits (w : ℕ) : ℕ → List (Bool × Bool) → List Bool
  | _,[] => []
  | j,(p,q)::bs =>
    (if p || q then literalBits w (p,j) else []) ++ bodyBits w (j+1) bs

theorem bodyBits_spec (w j : ℕ) (xs : List (Bool × Bool)) (rest : List Bool) :
    termBits w (interior xs.length j (pairBits xs++rest)) = bodyBits w j xs ++ [false] := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨p,q⟩ := a
    have H := ih (j+1)
    cases p <;> cases q <;> simp only [List.length_cons,bodyBits,pairBits,List.cons_append,interior,
      List.headD_cons,List.tail_cons,Bool.false_or,Bool.true_or,Bool.false_eq_true,if_true,if_false,
      List.nil_append,termBits,List.cons_bind,List.append_assoc] at * <;> rw [← H]

theorem scan_pairs (saved : Memory) (h : Head) (out : List Bool) (held w : ℕ)
    (digits rest : List Bool) (xs : List (Bool × Bool)) (hw : digits.length = w)
    (hval : value digits+xs.length < 2^w) :
    ∃ k ≤ xs.length*(10*w+14), ∃ lastDigits,
      lastDigits.length = w ∧
      Trace machine k (state loop saved h out xs.length held digits (pairBits xs++rest))
        (state loop saved h ((bodyBits w (value digits) xs).reverse++out)
          0 (held+xs.length) lastDigits rest) := by
  induction xs generalizing out held digits with
  | nil => exact ⟨0,Nat.zero_le _,digits,hw,.nil _⟩
  | cons a xs ih =>
    obtain ⟨p,q⟩ := a
    let r := pairBits xs++rest
    let b := mem saved xs.length (held+1) digits r
    let emit := if p || q then literalBits w (p,value digits) else []
    let nextOut := emit.reverse++out
    let incremented := Increment.inc digits
    have hi : incremented.length = w := by
      refine (Increment.inc_fixed_length digits ?_).trans hw
      rw [hw]
      simp only [List.length_cons] at hval
      omega
    have hnum : value incremented + xs.length < 2^w := by
      rw [Increment.inc_value]
      simp only [List.length_cons] at hval
      omega
    have h₀ := pair_prefix saved h out xs.length held digits r p q
    have h₁ : ∃ t ≤ 6*w+6, Trace machine t (config (pending p q) h b out)
      (config (increment Increment.scan) h b nextOut) := by
      by_cases hp : (p || q) = true
      · have ht := literal_trace p h b out digits (mem_index ..) (mem_temp ..)
        exact ⟨_,le_rfl,by simpa only [pending,hp,if_true,emit,nextOut,hw] using ht⟩
      · exact ⟨0,Nat.zero_le _,by simp only [pending,hp,if_false,nextOut,emit,List.reverse_nil,List.nil_append]; exact .nil _⟩
    obtain ⟨t,ht,h₁⟩ := h₁
    obtain ⟨u,hu,h₂⟩ := increment_trace h b nextOut digits (mem_index ..) (mem_scratch ..)
    have he : Function.update b indexWord (incremented.map Mark.bit) = mem saved xs.length (held+1) incremented r :=
      up_index saved _ _ _ _ _
    rw [he] at h₂
    obtain ⟨l,hl,lastDigits,hL,h₃⟩ := ih nextOut (held+1) incremented hi hnum
    have hF := ((h₀.append h₁).append h₂).append h₃
    simp only [List.length_cons,hw] at hval hu ⊢
    refine ⟨4+t+u+l,by rw [Nat.succ_mul]; omega,lastDigits,hL,?_⟩
    have hOut : (bodyBits w (value digits) ((p,q)::xs)).reverse++out =
        (bodyBits w (value incremented) xs).reverse++nextOut := by
      simp only [bodyBits,Increment.inc_value,incremented,emit,nextOut,List.reverse_append,List.append_assoc]
    rw [hOut,show held+(xs.length+1) = held+1+xs.length by omega]
    exact hF

end Grid.GreedyRun.FrameCode
