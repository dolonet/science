import Grid.GreedyRunFrameCode

/-! A literal emits its tag and sign, then streams the addressed
binary register in the required digit order. It retains that register
for the next increment. At the end of a term the same transfers reset
the register without changing its width. -/
namespace Grid.GreedyRun.FrameCode
open ApproxRun Complexity Complexity.Stream ScanDigits Control
open Capture (Memory tracks arity otherArity indexWord tempWord raw scratch)
open Stacks (Trace)

private theorem silent_filter (bits : List Mark) : (bits.filterMap TransferStack.silent.emit) = [] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simpa only [List.filterMap_cons,TransferStack.silent] using ih

private theorem echo_bits (bits : List Bool) : (bits.map Mark.bit).filterMap TransferStack.echo.emit = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have he : TransferStack.echo.emit (Mark.bit b) = some b := by cases b <;> rfl
    simp only [List.map_cons,List.filterMap_cons,he,ih]

private theorem zero_bits (bits : List Mark) :
    (bits.map TransferStack.zeroSilent.copy).reverse = List.replicate bits.length Mark.zero := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.reverse_cons,ih,List.length_cons]
    exact (List.replicate_add bs.length 1 Mark.zero).symm

private theorem first_echo (mem : Memory) (digits : List Bool)
    (hi : mem indexWord = digits.map Mark.bit) (ht : mem tempWord = []) :
    stageMem 0 mem tempWord = (digits.map Mark.bit).reverse := by
  simp [stageMem,route,TransferStack.silent,hi,ht]

private theorem restore_echo (mem : Memory) (ht : mem tempWord = []) : stageMem 1 (stageMem 0 mem) = mem := by
  have H67 : indexWord ≠ tempWord := by decide
  funext i
  by_cases hi : i = indexWord
  · subst i
    simp [stageMem,route,TransferStack.silent,TransferStack.echo,ht,H67]
  · by_cases hj : i = tempWord
    · subst i
      simpa only [stageMem,route,TransferStack.mem_left _ _ (Ne.symm H67)] using ht.symm
    · simp [stageMem,route,TransferStack.mem,Function.update,hi,hj]

theorem literal_trace (p : Bool) (h : Head) (mem : Memory) (out : List Bool) (digits : List Bool)
    (hi : mem indexWord = digits.map Mark.bit) (ht : mem tempWord = []) :
    Trace machine (6*digits.length+6) (config (literalMark p) h mem out)
      (config (increment Increment.scan) h mem
        ((literalBits digits.length (p,Pipeline.Binary.value digits)).reverse++out)) := by
  let b := stageMem 0 mem
  have h₀ : Trace machine 1 (config (literalMark p) h mem out) (config (literalSign p) h mem (true::out)) :=
    .single rfl
  have h₁ : Trace machine 1 (config (literalSign p) h mem (true::out))
      (config (transfer 0 TransferStack.start) h mem (p::true::out)) := .single rfl
  have h₂ := transfer_trace 0 h mem (p::true::out)
  have he : stageOut 0 mem (p::true::out) = p::true::out := by
    simp only [stageOut,route,silent_filter,List.reverse_nil,List.nil_append]
  rw [he] at h₂
  have h₃ := transfer_trace 1 h b (p::true::out)
  have ho : stageOut 1 b (p::true::out) = (literalBits digits.length (p,Pipeline.Binary.value digits)).reverse++out := by
    have hb : b tempWord = (digits.map Mark.bit).reverse := first_echo mem digits hi ht
    simp only [stageOut,route,hb,← List.map_reverse,echo_bits,List.reverse_reverse,literalBits,
      Increment.encode_stack,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
  rw [ho,restore_echo mem ht] at h₃
  have ht' : (b tempWord).length = digits.length := by simp [b,first_echo mem digits hi ht]
  have HR := ((h₀.append h₁).append h₂).append h₃
  have hk : 1+1+(3*digits.length+2)+(3*digits.length+2) = 6*digits.length+6 := by omega
  simp only [route,hi,List.length_map,ht',hk] at HR
  exact HR

theorem reset_trace (h : Head) (mem : Memory) (out : List Bool) (w : ℕ)
    (hi : (mem indexWord).length = w) (ht : mem tempWord = []) :
    Trace machine (6*w+5) (config termEnd h mem out)
      (config start h (Function.update mem indexWord (List.replicate w Mark.zero)) (false::out)) := by
  let b := stageMem 2 mem
  have h₀ : Trace machine 1 (config termEnd h mem out) (config (transfer 2 TransferStack.start) h mem (false::out)) :=
    .single rfl
  have h₁ := transfer_trace 2 h mem (false::out)
  have h₂ := transfer_trace 3 h b (false::out)
  have hquiet₂ : stageOut 2 mem (false::out) = false::out := by
    simp only [stageOut,route,show TransferStack.zeroSilent.emit = TransferStack.silent.emit from rfl,
      silent_filter,List.reverse_nil,List.nil_append]
  have hquiet₃ : stageOut 3 b (false::out) = false::out := by
    simp only [stageOut,route,silent_filter,List.reverse_nil,List.nil_append]
  rw [hquiet₂] at h₁
  rw [hquiet₃] at h₂
  have hb : b tempWord = List.replicate w Mark.zero := by
    simp only [b,stageMem,route,TransferStack.mem_right,zero_bits,hi,ht,List.append_nil]
  have he : stageMem 3 b = Function.update mem indexWord (List.replicate w Mark.zero) := by
    have H67 : indexWord ≠ tempWord := by decide
    funext j
    by_cases hj : j = indexWord
    · subst j
      have hbI : b indexWord = [] := by
        simp only [b,stageMem,route,TransferStack.mem_left _ _ H67]
      simp only [stageMem,route,TransferStack.mem_right,
        TransferStack.silent,List.map_id,List.reverse_replicate,hb,hbI,List.append_nil,Function.update_same]
    · by_cases hj' : j = tempWord
      · subst j
        simp [stageMem,route,TransferStack.mem_left _ _ (Ne.symm H67),Ne.symm H67,ht]
      · simp [b,stageMem,route,TransferStack.mem,Function.update,hj,hj']
  rw [he] at h₂
  have hbl : (b tempWord).length = w := by simp [hb]
  have HR := (h₀.append h₁).append h₂
  have hk : 1+(3*w+2)+(3*w+2) = 6*w+5 := by omega
  simp only [route,hi,hbl,hk] at HR
  exact HR

end Grid.GreedyRun.FrameCode
