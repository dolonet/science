import Grid.GreedyRunIncrement

/-! Count the input bits with a binary stack register. For a full
truth table the count is a power of two, so its trailing zeros give
the arity. The input head returns one cell from the right blank. -/
namespace Grid.GreedyRun.Arity
open ApproxRun Control
open Stacks (Trace)
open Capture (Memory tracks arity lengthStack scratch)

abbrev Label (cap : ℕ) := (Fin 4 × Fin (cap+1)) ⊕ Increment.Label

def count (cap : ℕ) : Label cap := Sum.inl (0,0)
def readArity {cap : ℕ} (a : Fin (cap+1)) : Label cap := Sum.inl (1,a)
def recordArity {cap : ℕ} (a : Fin (cap+1)) : Label cap := Sum.inl (2,a)
def done {cap : ℕ} (a : Fin (cap+1)) : Label cap := Sum.inl (3,a)

def capped (cap n : ℕ) : Fin (cap+1) := ⟨min cap n,by omega⟩
def increase {cap : ℕ} (a : Fin (cap+1)) : Fin (cap+1) := capped cap (a.val+1)

@[simp] theorem increase_capped (cap n : ℕ) : increase (capped cap n) = capped cap (n+1) := by
  apply Fin.ext
  simp only [increase,capped]
  omega

def halt : Label cap → Bool
  | .inl (q,_) => q.val == 3
  | _ => false

def command (cap : ℕ) : Label cap → Mark → Stacks.Op (Label cap) Mark tracks
  | .inl (q,a),i => match q.val with
    | 0 => if Virtual.blank i then .act (readArity 0) .left none else .act (Sum.inr Increment.scan) .stay none
    | 1 => .pop lengthStack (fun b => if let some .zero := b then recordArity a else done a)
    | 2 => .push arity .one (readArity (increase a))
    | _ => .act (done a) .stay none
  | .inr q,i => if (Increment.machine lengthStack scratch).halt q then .act (count cap) .right none
    else ((Increment.machine lengthStack scratch).command q i).map Sum.inr

def machine (cap : ℕ) : Stacks.Machine (Label cap) Mark tracks := ⟨count cap,halt,command cap⟩

def empty : Memory := fun _ => []

def mem (bits : List Bool) (n : ℕ) : Memory :=
  Function.update (Function.update empty lengthStack (bits.map Mark.bit)) arity (List.replicate n Mark.one)

def conf (q : Label cap) (h : Head) (bits : List Bool) (n : ℕ) : Stacks.State (Label cap) Mark tracks :=
  ⟨q,h,mem bits n,[]⟩

private theorem pack_eq (bits : List Bool) : Increment.pack lengthStack scratch empty bits 0 = mem bits 0 := by
  funext i
  fin_cases i <;> rfl

private theorem length_mem (bits : List Bool) (n : ℕ) : mem bits n lengthStack = bits.map Mark.bit := rfl
private theorem arity_mem (bits : List Bool) (n : ℕ) : mem bits n arity = List.replicate n Mark.one := rfl

private theorem update_length (bits bs : List Bool) (n : ℕ) :
    Function.update (mem bits n) lengthStack (bs.map Mark.bit) = mem bs n := by
  funext i
  by_cases a : i = lengthStack
  · subst i; rfl
  · simp [mem,Function.update,a]

private theorem update_arity (bits : List Bool) (n : ℕ) :
    Function.update (mem bits n) arity (List.replicate (n+1) Mark.one) = mem bits (n+1) := by
  funext i
  by_cases a : i = arity <;> simp [mem,Function.update,a]

theorem numeral_length (n : ℕ) : (Increment.numeral n).length ≤ n := by
  have hi : ∀ bits, (Increment.inc bits).length ≤ bits.length+1 := by
    intro bits
    induction bits with
    | nil => exact le_rfl
    | cons b bs ih =>
      cases b with
      | false => simp [Increment.inc]
      | true => simpa [Increment.inc] using Nat.succ_le_succ ih
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (hi _).trans (Nat.succ_le_succ ih)

private theorem loop_trace (cap : ℕ) (bits : List Bool) (p todo : ℕ) (h : Head)
    (H : Virtual.View bits p h) (L : p+todo = bits.length) :
    ∃ k ≤ todo*(4*bits.length+5)+1, ∃ h',
      Trace (machine cap) k (conf (count cap) h (Increment.numeral p) 0)
        (conf (readArity 0) h' (Increment.numeral bits.length) 0) ∧
      Virtual.View bits ((bits.length:ℤ)-1) h' := by
  induction todo generalizing p h with
  | zero =>
    have hp : p = bits.length := by omega
    have hb : Virtual.blank h.cell = true := by
      rw [H.current,Virtual.blank_readAt]
      exact Or.inr (by omega)
    refine ⟨1,by omega,h.move .left,?_ ,?_⟩
    · have he : (machine cap).step (conf (count cap) h (Increment.numeral p) 0) =
          conf (readArity 0) (h.move .left) (Increment.numeral bits.length) 0 := by
        simp [Stacks.Machine.step,machine,command,count,conf,hb,hp,Config.push]
      rw [← he]; exact .single rfl
    · simpa [hp,Virtual.offset,sub_eq_add_neg] using H.move .left
  | succ todo ih =>
    have hb : Virtual.blank h.cell ≠ true := by
      rw [H.current]
      intro e
      rcases (Virtual.blank_readAt bits p).mp e with e | e <;> omega
    let t := conf (Sum.inr Increment.scan : Label cap) h (Increment.numeral p) 0
    let u := conf (Sum.inr Increment.done : Label cap) h (Increment.numeral (p+1)) 0
    have h₀ : Trace (machine cap) 1 (conf (count cap) h (Increment.numeral p) 0) t := by
      have he : (machine cap).step (conf (count cap) h (Increment.numeral p) 0) = t := by
        simp [Stacks.Machine.step,machine,command,count,conf,hb,t,Head.move,Config.push]
      rw [← he]; exact .single rfl
    obtain ⟨k,hk,hK⟩ := Increment.increment_clean lengthStack scratch (by decide) empty h [] (Increment.numeral p)
    have hh : Trace (machine cap) k t u := by
      have he := hK.map (machine cap) Sum.inr (fun q i hq => by simp [machine,halt,command,hq])
      simpa only [Stacks.State.map,Increment.conf,pack_eq,t,u,conf,Increment.numeral] using he
    have h₁ : Trace (machine cap) 1 u (conf (count cap) (h.move .right) (Increment.numeral (p+1)) 0) := .single rfl
    have hView : Virtual.View bits ((p+1:ℕ):ℤ) (h.move .right) := by simpa [Virtual.offset] using H.move .right
    obtain ⟨n,hn,h',hT,hV⟩ := ih (p+1) _ hView (by omega)
    refine ⟨1+k+1+n,?_,h',((h₀.append hh).append h₁).append hT,hV⟩
    have hlen := numeral_length p
    rw [Nat.succ_mul]
    omega

private theorem arity_trace (cap : ℕ) (h : Head) (m n : ℕ) (a : Fin (cap+1)) :
    Trace (machine cap) (2*m+1) (conf (readArity a) h (List.replicate m false ++ [true]) n)
      (conf (done (capped cap (a.val+m))) h [] (n+m)) := by
  induction m generalizing n a with
  | zero =>
    have ha : capped cap a.val = a := by apply Fin.ext; simp [capped]; have := a.isLt; omega
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,ha,List.replicate,List.nil_append]
    have he : (machine cap).step (conf (readArity a) h [true] n) = conf (done a) h [] n := by
      simp only [Stacks.Machine.step,machine,command,conf,readArity,length_mem,List.map_cons,List.map_nil,
        List.head?_cons,Mark.bit,List.tail_cons,update_length]
      exact congrArg (fun s => Stacks.State.mk (done a) h s []) (update_length [true] [] n)
    rw [← he]; exact .single rfl
  | succ m ih =>
    let t := conf (recordArity a) h (List.replicate m false ++ [true]) n
    have e₁ : (machine cap).step (conf (readArity a) h (List.replicate (m+1) false ++ [true]) n) = t := by
      simp only [Stacks.Machine.step,machine,command,conf,readArity,length_mem,List.replicate_succ,List.cons_append,
        List.map_cons,List.head?_cons,Mark.bit,List.tail_cons,← List.map_cons,update_length,t]
    have e₂ : (machine cap).step t = conf (readArity (increase a)) h (List.replicate m false ++ [true]) (n+1) := by
      simp only [Stacks.Machine.step,machine,command,conf,t,recordArity,arity_mem,← List.replicate_succ,update_arity]
    have h₁ : Trace (machine cap) 1 _ t := by rw [← e₁]; exact .single rfl
    have h₂ : Trace (machine cap) 1 t (conf (readArity (increase a)) h (List.replicate m false ++ [true]) (n+1)) := by
      rw [← e₂]; exact .single rfl
    have ha : capped cap ((increase a).val+m) = capped cap (a.val+(m+1)) := by
      apply Fin.ext; simp only [increase,capped]; omega
    have HR := (h₁.append h₂).append (ih (n+1) (increase a))
    rw [ha] at HR
    have HN : 1+1+(2*m+1) = 2*(m+1)+1 := by omega
    have HM : n+1+m = n+(m+1) := by omega
    rwa [HN,HM] at HR

def work (m : ℕ) : Memory := mem [] m

theorem arity_program (cap : ℕ) (T : Truth) :
    ∃ k ≤ T.bits.length*(4*T.bits.length+5)+2*T.arity+2, ∃ h,
      Trace (machine cap) k ((machine cap).init T.bits)
        ⟨done (capped cap T.arity),h,work T.arity,[]⟩ ∧ Virtual.View T.bits ((T.bits.length:ℤ)-1) h := by
  obtain ⟨n,hn,h',H,hV⟩ := loop_trace cap T.bits 0 T.bits.length (Head.readInput T.bits)
    (Virtual.View.initial _) (by simp)
  rw [T.full,Increment.power_numeral] at H
  have H' := arity_trace cap h' T.arity 0 (0 : Fin (cap+1))
  have he : conf (count cap) (Head.readInput T.bits) (Increment.numeral 0) 0 = (machine cap).init T.bits := by
    simp only [Stacks.Machine.init,machine,conf,Increment.numeral,mem,List.map_nil,List.replicate]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [he] at H
  refine ⟨n+(2*T.arity+1),by omega,h',?_,hV⟩
  simpa only [Fin.val_zero,Nat.zero_add,conf,work] using H.append H'

end Grid.GreedyRun.Arity
