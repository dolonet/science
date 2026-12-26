import Grid.GreedyRunHeaderBuild
import Grid.GreedyRunTransferStack

/-! Print the ordinary DNF header, restore the unary arity, reserve
a fixed-width zero literal index, and reverse the captured frame stream. -/
namespace Grid.GreedyRun.HeaderPrint
open ApproxRun Complexity Complexity.Stream ScanDigits Control
open Capture (Memory tracks arity otherArity indexWord tempWord raw output scratch)
open Stacks (Trace)
open TransferStack (Action)

abbrev Label := (Fin 4 × Mark) ⊕ (Fin 4 × TransferStack.Label)

def check : Label := Sum.inl (0,.blank)
def replace (b : Mark) : Label := Sum.inl (1,b)
def gap : Label := Sum.inl (2,.blank)
def done : Label := Sum.inl (3,.blank)
def transfer (j : Fin 4) (q : TransferStack.Label) : Label := Sum.inr (j,q)
def start : Label := transfer 0 TransferStack.start

def route (i : Fin 4) : Fin tracks × Fin tracks × Action := match i.val with
  | 0 => (otherArity,arity,TransferStack.silent)
  | 1 => (indexWord,tempWord,TransferStack.clock)
  | 2 => (tempWord,indexWord,TransferStack.zeroEcho)
  | _ => (output,raw,TransferStack.silent)

def returnTo (j : Fin 4) : Label := match j.val with
  | 0 => check
  | 1 => gap
  | 2 => transfer 3 TransferStack.start
  | _ => done

def sub (j : Fin 4) := TransferStack.machine (route j).1 (route j).2.1 (route j).2.2

def machine : Stacks.Machine Label Mark tracks where
  start := start
  halt q := match q with | .inl (q,_) => q.val == 3 | _ => false
  command q i := match q with
    | .inl (q,b) => match q.val with
      | 0 => .pop indexWord (fun a => replace (a.getD .zero))
      | 1 => .push indexWord b (transfer 1 TransferStack.start)
      | 2 => .act (transfer 2 TransferStack.start) .stay (some false)
      | _ => .act done .stay none
    | .inr (j,q) => if (sub j).halt q then .act (returnTo j) .stay none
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
  have HR := HH.append hend
  exact HR

private theorem register_nonempty (m : ℕ) (hm : m ≠ 0) : Increment.numeral m ≠ [] := by
  intro h
  have he := Increment.numeral_value m
  rw [h,Pipeline.Binary.value_nil] at he
  exact hm he.symm

theorem normalize_trace (h : Head) (mem : Memory) (out : List Bool) (m : ℕ)
    (H : mem indexWord = (Increment.numeral m).map Mark.bit) :
    Trace machine 2 (config check h mem out)
      (config (transfer 1 TransferStack.start) h
        (Function.update mem indexWord ((Increment.paddedNumeral m).map Mark.bit)) out) := by
  let x := (mem indexWord).head?.getD .zero
  let t := config (replace x) h (Function.update mem indexWord (mem indexWord).tail) out
  have h₁ : Trace machine 1 (config check h mem out) t := .single rfl
  have hT : x::(mem indexWord).tail = (Increment.paddedNumeral m).map Mark.bit := by
    change (mem indexWord).head?.getD .zero::(mem indexWord).tail = _
    rw [H]
    by_cases hm : m = 0
    · subst m; rfl
    · have hN := register_nonempty m hm
      simp only [Increment.paddedNumeral,if_neg hm]
      cases hs : Increment.numeral m with
      | nil => contradiction
      | cons b bs => simp [hs]
  have he : machine.step t = config (transfer 1 TransferStack.start) h
        (Function.update mem indexWord ((Increment.paddedNumeral m).map Mark.bit)) out := by
    simp only [Stacks.Machine.step,machine,config,t,replace,Function.update_same,Head.move,Config.push]
    rw [hT]
    congr 1
    funext j
    by_cases hj : j = indexWord <;> simp [Function.update,hj]
  have h₂ : Trace machine 1 t (config (transfer 1 TransferStack.start) h
      (Function.update mem indexWord ((Increment.paddedNumeral m).map Mark.bit)) out) := by
    rw [← he]; exact .single rfl
  exact h₁.append h₂

private theorem clock_bits (bits : List Bool) :
    ((bits.map Mark.bit).filterMap TransferStack.clock.emit).reverse = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.filterMap_cons,show TransferStack.clock.emit (Mark.bit b) = some true by rfl,
      List.reverse_cons,ih,List.length_cons]
    exact (List.replicate_add bs.length 1 true).symm

private theorem echo_bits (bits : List Bool) : (bits.map Mark.bit).filterMap TransferStack.zeroEcho.emit = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have he : TransferStack.zeroEcho.emit (Mark.bit b) = some b := by cases b <;> rfl
    simp only [List.map_cons,List.filterMap_cons,he,ih]

private theorem zero_bits (bits : List Mark) :
    (bits.map TransferStack.zeroEcho.copy).reverse = List.replicate bits.length Mark.zero := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.reverse_cons,ih,List.length_cons]
    exact (List.replicate_add bs.length 1 Mark.zero).symm

private theorem silent_filter (bits : List Mark) : (bits.filterMap TransferStack.silent.emit) = [] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa only [List.filterMap_cons,TransferStack.silent] using ih

def Prepared (mem : Memory) (m : ℕ) (bits : List Bool) : Prop :=
  mem arity = List.replicate m Mark.one ∧ mem raw = bits.map Mark.bit ∧
  mem indexWord = List.replicate (outputWidth m) Mark.zero ∧ mem tempWord = [] ∧
  mem scratch = [] ∧ mem otherArity = []

theorem print_trace (m : ℕ) (bits : List Bool) (h : Head) (mem : Memory) (out : List Bool)
    (ha : mem arity = []) (hb : mem otherArity = List.replicate m Mark.one)
    (hi : mem indexWord = (Increment.numeral m).map Mark.bit) (ht : mem tempWord = [])
    (hr : mem raw = []) (hs : mem scratch = []) (ho : mem output = (bits.map Mark.bit).reverse) :
    ∃ k ≤ 9*m+3*bits.length+17, ∃ mem',
      Trace machine k (config start h mem out)
        (config done h mem' ((rowHeader m (outputWidth m)).reverse++out)) ∧ Prepared mem' m bits := by
  let a := stageMem 0 mem
  let b := Function.update a indexWord ((Increment.paddedNumeral m).map Mark.bit)
  let c := stageMem 1 b
  let d := stageMem 2 c
  let e := stageMem 3 d
  let digits := Increment.paddedNumeral m
  let clockOut := (List.replicate (outputWidth m) true) ++ out
  have haO : stageOut 0 mem out = out := by simp only [stageOut,route,silent_filter,List.reverse_nil,List.nil_append]
  have haI : a indexWord = (Increment.numeral m).map Mark.bit := by
    simp [a,stageMem,route,TransferStack.mem,Function.update,arity,otherArity,indexWord,hi]
  have hbI : b indexWord = digits.map Mark.bit := Function.update_same ..
  have hbT : b tempWord = [] := by simp [b,a,stageMem,route,TransferStack.mem,Function.update,
    indexWord,tempWord,arity,otherArity,ht]
  have hcT : c tempWord = (digits.map Mark.bit).reverse := by simp [c,stageMem,route,TransferStack.clock,hbT,hbI]
  have hcO : stageOut 1 b out = clockOut := by
    simp only [stageOut,route,hbI,clock_bits,digits,Increment.paddedNumeral_length,clockOut]
  have hdO : stageOut 2 c (false::clockOut) = (rowHeader m (outputWidth m)).reverse++out := by
    simp only [stageOut,route,hcT,← List.map_reverse,echo_bits,List.reverse_reverse,clockOut,rowHeader,unary,
      List.reverse_append,List.reverse_cons,List.reverse_replicate,List.singleton_append,List.append_assoc]
    congr 1
    have he := Increment.encode_stack digits
    rw [Increment.paddedNumeral_length,Increment.paddedNumeral_value] at he
    rw [he,List.reverse_reverse]
  have hn : (b indexWord).length = outputWidth m := by simp [hbI,digits,Increment.paddedNumeral_length]
  have ht' : (c tempWord).length = outputWidth m := by simp [hcT,digits,Increment.paddedNumeral_length]
  have hdo : d output = (bits.map Mark.bit).reverse := by
    simp [d,c,b,a,stageMem,route,TransferStack.mem,Function.update,output,arity,otherArity,indexWord,tempWord,ho]
  have h₀ := transfer_trace 0 h mem out
  rw [haO] at h₀
  have h₁ := normalize_trace h a out m haI
  have h₂ := transfer_trace 1 h b out
  rw [hcO] at h₂
  have h₃ : Trace machine 1 (config gap h c clockOut) (config (transfer 2 TransferStack.start) h c (false::clockOut)) := .single rfl
  have h₄ := transfer_trace 2 h c (false::clockOut)
  rw [hdO] at h₄
  have h₅ := transfer_trace 3 h d ((rowHeader m (outputWidth m)).reverse++out)
  have heO : stageOut 3 d ((rowHeader m (outputWidth m)).reverse++out) = (rowHeader m (outputWidth m)).reverse++out := by
    simp only [stageOut,route,silent_filter,List.reverse_nil,List.nil_append]
  rw [heO] at h₅
  let n₀ := 3*(mem otherArity).length+2
  let n₁ := 3*(b indexWord).length+2
  let n₂ := 3*(c tempWord).length+2
  let n₃ := 3*(d output).length+2
  refine ⟨n₀+2+n₁+1+n₂+n₃,?_ ,e,(((((h₀.append h₁).append h₂).append h₃).append h₄).append h₅),?_⟩
  · have hw : outputWidth m ≤ m+1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
    simp only [n₀,n₁,n₂,n₃,hb,List.length_replicate,hn,ht',hdo,List.length_reverse,List.length_map]
    omega
  · have hda : d arity = List.replicate m Mark.one := by
      simp [d,c,b,a,stageMem,route,TransferStack.mem,Function.update,arity,otherArity,indexWord,tempWord,
        ha,hb,TransferStack.silent]
    have hdr : d raw = [] := by
      simp [d,c,b,a,stageMem,route,TransferStack.mem,Function.update,raw,arity,otherArity,indexWord,tempWord,hr]
    have hcI : c indexWord = [] := by simp [c,stageMem,route,TransferStack.mem,Function.update,indexWord,tempWord]
    have hdi : d indexWord = List.replicate (outputWidth m) Mark.zero := by
      change (((c tempWord).map TransferStack.zeroEcho.copy).reverse++c indexWord) = _
      rw [zero_bits,ht',hcI,List.append_nil]
    have hds : d scratch = [] := by
      simp [d,c,b,a,stageMem,route,TransferStack.mem,Function.update,scratch,arity,otherArity,indexWord,tempWord,hs]
    have hdb : d otherArity = [] := by
      simp [d,c,b,a,stageMem,route,TransferStack.mem,Function.update,otherArity,arity,indexWord,tempWord]
    have hdt : d tempWord = [] := by simp [d,stageMem,route,TransferStack.mem,tempWord,indexWord]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp [e,stageMem,route,TransferStack.mem,Function.update,output,raw,arity,indexWord,tempWord,scratch,
        otherArity,hda,hdr,hdi,hdt,hds,hdb,hdo,TransferStack.silent]

end Grid.GreedyRun.HeaderPrint
